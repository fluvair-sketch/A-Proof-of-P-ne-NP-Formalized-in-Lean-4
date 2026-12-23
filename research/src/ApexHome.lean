import ApexKernel

/-! Exact pointed obstruction. Nothing about Reidemeister
moves is assumed. Any homeomorphism preserving the marked zero
would restrict to a homeomorphism of the punctured spaces. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical ContinuousMap
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def puncture (U : Set Point) := {p | p∈U ∧ p≠0}
def based (U V : Set Point) : Prop :=
  ∃ f : ↥U ≃ₜ ↥V, ∀ p, (f p).val=0 ↔ p.val=0

variable {U V : Set Point}
theorem identical (e : U=V) : based U V := by
  subst V
  exact ⟨Homeomorph.refl _,fun _ => Iff.rfl⟩
def cut (f : ↥U ≃ₜ ↥V) (h : ∀ p, (f p).val=0 ↔ p.val=0) :
    ↥(puncture U) ≃ₜ ↥(puncture V) where
  toFun p := ⟨_,(f ⟨p.val,p.2.1⟩).2,fun t => p.2.2 ((h _).mp t)⟩
  invFun q := ⟨_,(f.symm ⟨q.val,q.2.1⟩).2,fun t => q.2.2 (by
    have k := (h (f.symm ⟨q.val,q.2.1⟩)).mpr t
    rw [f.apply_symm_apply] at k
    exact k)⟩
  left_inv p := Subtype.ext (congrArg (fun x : ↥U => x.val) (f.symm_apply_apply ⟨p.val,p.2.1⟩))
  right_inv q := Subtype.ext (congrArg (fun x : ↥V => x.val) (f.apply_symm_apply ⟨q.val,q.2.1⟩))
  continuous_toFun := by
    have k : Continuous (fun p : ↥(puncture U) => (⟨p.val,p.2.1⟩ : ↥U)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (f.continuous.comp k)).subtype_mk _
  continuous_invFun := by
    have k : Continuous (fun p : ↥(puncture V) => (⟨p.val,p.2.1⟩ : ↥V)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (f.symm.continuous.comp k)).subtype_mk _

theorem punctured (g : Overall.clean z) (p q s : Bool) :
    Nonempty (↥(puncture (projected p q z s)) ≃ₕ ↥(sectionAt p q z s)) := by
  rw [total g,ray g]
  exact ⟨equivalence _ _⟩

theorem no_map (g : Overall.clean z)
    (v : parity p q z true false false true=true) :
    ¬based (projected p q z false) (projected p q z true) := by
  rintro ⟨f,h⟩
  obtain ⟨a⟩ := punctured g p q false
  obtain ⟨b⟩ := punctured g p q true
  exact (exact g).mp v ⟨(a.symm.trans (cut f h).toHomotopyEquiv).trans b⟩

theorem seen (g : Overall.clean z) :
    projected p q z false=projected p q z true ↔ parity p q z true false false true=false := by
  constructor
  · exact fun e => Bool.eq_false_iff.mpr (fun v => no_map g v (identical e))
  intro e
  rw [Bool.eq_false_iff,ne_eq,raw_parity g] at e
  rw [total g,total g]
  by_cases h : Tandem.test z
  · have r : mode z=false := decide_eq_false (fun m => m h)
    rw [r]
    ext y
    simp only [body,Set.mem_ofPred_eq,support,actual,face,Bool.false_eq_true,false_implies]
  have u : p≠q := fun k => e ⟨rfl,rfl,rfl,rfl,k,h⟩
  have w (s) : selected p q s=false := by
    cases p <;> cases q <;> cases s <;> simp_all [selected]
  rw [w,w]

theorem geometric (g : Overall.clean z) :
    parity p q z true false false true=true ↔
      ¬based (projected p q z false) (projected p q z true) := by
  refine ⟨no_map g,fun n => ?_⟩
  by_contra e
  exact n (identical ((seen g).mpr (Bool.eq_false_iff.mpr e)))

end
end KnotRoundTrip.Next.Shore.Apex.Gate
