import CPhysical
import CTernary

/-! A controlled address switch. Every formula has exactly two legal
three-literal clauses. Any two test prefixes differ in two even positions,
have equal counts, and differ neither in the first pair nor at the tip.
The all-true assignment remains a public witness for every source. -/
namespace KnotRoundTrip.Next.Needle
open Complexity Complexity.SAT
open VerifierLift.Public (force force_iff)
open VerifierLift.Source (Word)
open BarrierRoundTrip
open scoped Classical
noncomputable section

variable {n : ℕ}
def atPos (i : Fin n) := 2*i.val+2
def padPos (i : Fin n) := 2*(n-i.val)
def capClause (j : ℕ) : Clause := [⟨true,j⟩,⟨false,j⟩,⟨true,j⟩]
def form (i : Fin n) : CNF := [force (atPos i) true,capClause (padPos i)]
def source (i : Fin n) : Word := (form i).encode
def pref (i : Fin n) : Word :=
  List.replicate (atPos i) false ++ true::List.replicate (2*n+6-atPos i-1) false
def query (i j : Fin n) : LivePairs.Query := (source i,pref j)
def tape (i j : Fin n) := pair (source i) (pref j)

theorem legal (i : Fin n) : (form i).Is3CNF := by
  intro c h
  simp only [form,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> rfl

theorem length (i : Fin n) : (source i).length=12*n+40 := by
  simp only [source,form,force,capClause,CNF.length_encode,Clause.length_encode,
    List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,atPos,padPos]
  omega

theorem width (i : Fin n) : (pref i).length=2*n+6 := by
  simp only [pref,List.length_append,List.length_cons,List.length_replicate,atPos];omega

theorem letter (i : Fin n) {p : ℕ} (h : p<2*n+6) :
    (pref i)[p]?=some (decide (atPos i=p)) := by
  have le : atPos i≤2*n := by unfold atPos;omega
  rw [pref]
  by_cases sm : p<atPos i
  · rw [List.getElem?_append_left (by simpa using sm)]
    simp [sm,sm.ne.symm]
  rw [List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate]
  by_cases e : p=atPos i
  · subst p;simp
  obtain ⟨q,s⟩ : ∃ q, p-atPos i=q+1 := ⟨p-atPos i-1,by omega⟩
  rw [s,List.getElem?_cons_succ,List.getElem?_replicate,ite_eq_left (by omega)]
  simp [Ne.symm e]

theorem binary (i j : Fin n) : PairedCone.Alternate (pref i) (pref j) := by
  refine ⟨by rw [width,width],by rw [width];omega,fun p odd => ?_⟩
  by_cases sm : p<2*n+6
  · rw [letter _ sm,letter _ sm,decide_eq_false (show atPos i≠p by unfold atPos;omega),
      decide_eq_false (show atPos j≠p by unfold atPos;omega)]
  rw [List.getElem?_eq_none (by rw [width];omega),List.getElem?_eq_none (by rw [width];omega)]

theorem counts (i j : Fin n) (b : Bool) : (pref i).count b=(pref j).count b := by
  cases b <;> simp [pref,atPos,List.count_replicate]
  omega

theorem truth (i : Fin n) (w : Word) :
    CNF.eval w (form i)=true ↔ Assignment.get w (atPos i)=true := by
  have always (j) : Clause.eval w (capClause j)=true := by
    simp [capClause,Clause.eval,Lit.eval]
  simp [form,always,force_iff]

theorem witness (i j : Fin n) (w : Word) :
    CNF.eval (pref j++w) (form i)=true ↔ i=j := by
  have lim : atPos i<2*n+6 := by unfold atPos;omega
  rw [truth,Assignment.get,List.getElem?_append_left (by rwa [width]),letter j lim,
    Option.getD_some,decide_eq_true_eq]
  unfold atPos
  omega

theorem label (i j : Fin n) : LivePairs.yes (query i j) ↔ i=j := by
  constructor
  · rintro ⟨w,⟨⟨φ,h,_,e⟩,_⟩,t,rfl⟩
    have id : form i=φ := CNF.encode_injective h
    subst φ
    exact (witness i j t).mp e
  · intro e
    refine ⟨pref j,⟨⟨form i,rfl,?_,?_⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal i)⟩,List.prefix_rfl⟩
    · change (pref j).length≤(source i).length+1
      rw [width,length];omega
    · simpa using (witness i j []).mpr e

theorem bright (i : Fin n) : source i∈Control.bright := by
  apply (Control.bright_iff _).mpr
  refine ⟨⟨form i,rfl,by simp,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal i)⟩
  rw [truth,Assignment.get,List.getElem?_replicate,ite_eq_left (by rw [length];unfold atPos;omega)]
  rfl

theorem twins (i j : Fin n) (ne : i≠j) :
    LivePairs.yes (query i i) ∧ ¬LivePairs.yes (query i j) ∧
    LivePairs.view 2 (query i i)=LivePairs.view 2 (query i j) ∧
    (∀ b : Bool,(tape i i).count b=(tape i j).count b) ∧
    Collision.turn (query i i)=Collision.turn (query i j) ∧
    FoxProbe.alt (tape i i)=FoxProbe.alt (tape i j) := by
  have e (b : Bool) : (tape i i).count b=(tape i j).count b := by
    rw [tape,tape,Scan.packet,Scan.packet,counts i j]
  have m : Collision.turn (query i i)=Collision.turn (query i j) := by
    change B2.exp (tape i i)=B2.exp (tape i j)
    rw [Collision.counts,Collision.counts,e true,e false]
  refine ⟨(label _ _).mpr rfl,mt (label i j).mp ne,
    PairedCone.same _ _ _ (binary i j),e,m,?_⟩
  have zero (k : ℕ) : FoxProbe.alt (List.replicate k false)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,FoxProbe.alt,ih,sub_zero];rfl
  have two (l : ℕ) (s : Word) :
      FoxProbe.alt (List.replicate (2*l) false ++ s)=FoxProbe.alt s := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ,
        List.cons_append,List.cons_append,FoxProbe.alt,FoxProbe.alt,sub_sub_cancel,ih]
  have one (u : Fin n) : FoxProbe.alt (pref u)=1 := by
    rw [pref,show atPos u=2*(u.val+1) by unfold atPos;omega,two,FoxProbe.alt,zero,sub_zero]
    rfl
  rw [tape,tape,FoxProbe.paired,FoxProbe.paired,one,one]

end
end KnotRoundTrip.Next.Needle
