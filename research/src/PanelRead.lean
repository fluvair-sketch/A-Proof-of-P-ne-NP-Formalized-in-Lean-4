import PanelSignal
import PanelVisible
import TandemThree

/-! The middle board records one semantic bit per triple. A fixed reverse expansion from that board recovers every solution on this family. The other compression has exactly the same word for all sheets. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

variable {L : Layout n m} {H G : Sheet n} {e : Test n}
def allOn (φ : CNF) (e : Test n) :=
  ∃ w, CNF.evalTotal w φ=true ∧ ∀ j, w (atLane e j).val=true
def content (n : ℕ) (φ : CNF) : Sheet n := fun e => decide (¬allOn φ e)
theorem semantic (φ : CNF) (e : Test n) :
    allOn φ e ↔ Tandem.triple φ (atLane e 0).val (atLane e 1).val (atLane e 2).val
      true true true := by
  constructor
  · rintro ⟨w,v,b⟩; exact ⟨w,v,b 0,b 1,b 2⟩
  rintro ⟨w,v,d,f,g⟩
  exact ⟨w,v,by intro i;fin_cases i;exact d;exact f;exact g⟩
theorem filled : allOn (formula L H) e ↔ H e=false := by
  constructor
  · rintro ⟨w,v,b⟩
    exact Bool.eq_false_iff.mpr fun g => ((actual _ _ _).mp v).2.2.2.2 e g b
  intro g
  have f : Apex.face (H e) true true true false false true := by simp [Apex.face,g]
  let a := lift L e true true true false false true
  refine ⟨push a,(material _ _ _).mpr (admissible f),?_⟩
  intro j
  change pull (m:=m) (push a) (data (atLane e j))=true
  rw [section_eq]
  exact issued.mpr (by fin_cases j <;> rfl)
theorem round (L : Layout n m) (H : Sheet n) : content n (formula L H)=H := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [content,decide_eq_true_eq,filled]
  simp

def agrees (φ ψ : CNF) := ∀ w, CNF.evalTotal w φ=true ↔ CNF.evalTotal w ψ=true
theorem same_content {φ ψ : CNF} (b : agrees φ ψ) : content n φ=content n ψ := by
  funext e
  exact decide_eq_decide.mpr (not_congr (exists_congr fun w => and_congr (b w) Iff.rfl))
theorem full_return {φ : CNF} (h : agrees φ (formula L H)) :
    formula L (content n φ)=formula L H ∧ agrees φ (formula L (content n φ)) := by
  rw [same_content h,round]
  exact ⟨rfl,h⟩

def commonMiddle (L : Layout n m) := Overall.compress (formula L (fun _ => false)).encode
theorem common_word (L : Layout n m) (H : Sheet n) :
    Overall.compress (formula L H).encode=commonMiddle L := same_middle _ _ _
theorem blind (L : Layout n m) (e : Test n)
    (D : List Bool → Test n → Bool) :
    ∃ H, D (Overall.compress (formula L H).encode) e ≠ signal L H e := by
  refine ⟨fun _ => !(D (commonMiddle L) e),?_⟩
  rw [common_word,exact_signal]; simp

theorem same_relation (L : Layout n m) (H G : Sheet n) :
    agrees (formula L H) (formula L G) ↔ H=G := by
  constructor
  · intro h
    simpa only [round] using (same_content (n:=n) h)
  · rintro rfl; exact fun _ => Iff.rfl
theorem peak (L : Layout n m) (H : Sheet n) (e : Test n) :
    sees L H e true true true false false true ↔ H e=false := by
  rw [original,Apex.actual];simp [Apex.face]
def task (H : Sheet n) := ∃ e, H e=false
theorem objective (L : Layout n m) (H : Sheet n) :
    task H ↔ ∃ e, sees L H e true true true false false true :=
  exists_congr fun _ => (peak _ _ _).symm
theorem positive (L : Layout n m) (H : Sheet n) (e : Test n) :
    (formula L H).encode ∈ ThreeSAT.language := by
  rw [ThreeSAT.encode_mem_language_iff,and_iff_right (typed _ _),
      CNF.satisfiable_iff_functionSatisfiable_internal]
  have g : Apex.face (H e) false false false false false false := by simp [Apex.face]
  exact ⟨_,(material _ _ _).mpr (admissible g)⟩

end
end KnotRoundTrip.Next.Shore.Panel
