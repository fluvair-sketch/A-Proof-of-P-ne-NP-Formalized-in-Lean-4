import JLocalGate

/-! A literal control against exchanging the two quantifiers. For
any finite set of sources a *single* public gate is correct there,
is sound everywhere, and refuses every address elsewhere. -/
namespace KnotRoundTrip.Next.Jones.Laurent.Table
open Complexity BarrierRoundTrip Brunnian
open Thread (Public Built ports allowed marked)
open Weave.OddCube (Corner)
open Plain (sound price)
open Stars (W live)
open scoped Classical
noncomputable section

def exceptions (S : Finset W) (g : W → W) :=
  (S ×ˢ (S.biUnion ports)).filter (fun v => v.2∈ports v.1 ∧ live (g v.1) v.2)
def lookup (T : Finset (W × W)) (x a : W) := decide ((x,a)∉T)
def screen (S : Finset W) (g : W → W) := lookup (exceptions S g)

theorem publicLookup (T : Finset (W × W)) : Public (lookup T) := by
  have read : FPPred (fun z => (pairFst z,pairSnd z)∈T) := by
    induction T using Finset.induction_on with
    | empty => exact (FPPred.const False).of_iff fun _ => by simp
    | insert a _ _ ih =>
      have x := Board.eq_fp pairFst_mem_FP (constFn_mem_FP a.1)
      have y := Board.eq_fp pairSnd_mem_FP (constFn_mem_FP a.2)
      exact ((x.and y).or ih).of_iff fun _ => by simp [Prod.ext_iff]
  exact read.not.of_iff fun _ => decide_eq_true_iff.symm

variable {x : W} {S : Finset W} {g : W → W}
theorem safety (S : Finset W) (g : W → W) (x : W) : sound x (g x) (screen S g x) := by
  intro a _ e
  have m := not_not.mp (of_decide_eq_false e)
  exact (Finset.mem_filter.mp m).2.2

theorem matching (b : ∀ x, Built x (g x)) (inS : x∈S) :
    Plain.matching x (g x) (screen S g x) := by
  intro a t
  have y := (b x).2.1 a |>.mpr (allowed.mp t)
  have m : a∈S.biUnion ports := Finset.mem_biUnion.mpr ⟨x,inS,t⟩
  apply Bool.eq_iff_iff.mpr
  simp [screen,lookup,exceptions,inS,t,m,marked,Shores.hole,y]

theorem avoid (b : ∀ x, Built x (g x)) (S : Finset W) :
    ∃ d : Register.Gate, Public d ∧ (∀ x, sound x (g x) (d x)) ∧
      (∀ x∈S, ∀ i : Corner, Union.mark x (g x) (d x) i false≠0 ∧
        Union.mark x (g x) (d x) i true=0 ∧ flat x (g x) (d x) i true) ∧
      (∀ x∉S, 5≤price x (g x) (d x)) := by
  refine ⟨screen S g,publicLookup _,safety _ _,fun x t i => ?_,fun x e => ?_⟩
  · have m := (Register.characterization _ _ _).mpr (matching b t)
    have q := safety S g x
    exact ⟨(Union.threshold (b x) q i).1,(Gate.equality (b x) q i).1.mpr m,
      (all_empty i (b x) q).mpr m⟩
  · have d : screen S g x=(fun _ => true) := by
      funext a;simp [screen,lookup,exceptions,e]
    rw [d];exact (Top.never_three (b x)).2

theorem pointwise (b : ∀ x, Built x (g x)) (i : Corner) (x : W) :
    ∃ d : Register.Gate, Public d ∧ (∀ z, sound z (g z) (d z)) ∧
      Union.mark x (g x) (d x) i false≠0 ∧ Union.mark x (g x) (d x) i true=0 := by
  obtain ⟨d,p,q,h,_⟩ := avoid b {x}
  exact ⟨d,p,q,(h _ (Finset.mem_singleton_self _) i).1,(h _ (Finset.mem_singleton_self _) i).2.1⟩
end
end KnotRoundTrip.Next.Jones.Laurent.Table
