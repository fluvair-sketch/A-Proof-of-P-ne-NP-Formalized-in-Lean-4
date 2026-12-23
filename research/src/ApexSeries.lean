import ApexCommon

/-! Finite lists of visible addresses can be printed without
advice. Every tag-zero position uses exactly the ordinary
positive assignment of the prefix. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

theorem padded {T : Bits → ℕ} (f : UnaryFn T) (n : ℕ) (v : TotalAssignment)
    (h : ∀ i≥n, v i=b) : FPPred (fun z => v (T z)=true) := by
  induction n generalizing T v with
  | zero =>
    have k : FPPred (fun _ : Bits => b=true) := FPPred.const _
    exact k.of_iff (fun z => by rw [h _ (Nat.zero_le _)])
  | succ n ih =>
    have at₀ := FPPred.eq f (UnaryFn.const 0)
    have first : FPPred (fun _ : Bits => v 0=true) := FPPred.const _
    have rest := ih (f.sub (UnaryFn.const 1)) (fun i => v (i+1))
      (fun i g => h _ (Nat.succ_le_succ g))
    refine (Fence.branch at₀ first rest).of_iff fun z => ?_
    by_cases g : T z=0
    · simp [g]
    simp [g,Nat.sub_add_cancel (show 1≤T z by omega)]

theorem tail_fp (v : TotalAssignment) (n : ℕ) (h : ∀ i≥n, v i=b) : make v∈FP := by
  have j := Overall.size_fp.comp pairFst_mem_FP
  have i := UnaryFn.index
  have f := (FPPred.getBit (mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp true)) i).not
  have k := padded (i.sub j) n v h
  have d : FPPred (fun x => join (pairFst x) (Overall.best (pairFst x)) v (pairSnd x).length=true) := by
    refine (Fence.branch (FPPred.lt i j) f k).of_iff fun z => ?_
    split
    · next t => simp [join,t,Overall.best,Assignment.get]
    next t => simp [join,t]
  have l : UnaryFn size := (UnaryFn.length (fast false false)).add (UnaryFn.const 1)
  unfold make Assignment.ofFn
  apply bitwise_mem_FP l.mem_FP d.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  cases join z (Overall.best z) v i <;> rfl

theorem send_fp (s t h x y l : Bool) : send s t h x y l∈FP := by
  apply tail_fp (b:=!t) _ 9
  intro i k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' k
  rfl

def handler (a : Bits) : Bits → Bits :=
  send (Assignment.get a 0) (Assignment.get a 1) (Assignment.get a 2)
    (Assignment.get a 3) (Assignment.get a 4) (Assignment.get a 5)
theorem branch {F : Bits → Bool → Bits} (f : FPPred (fun z => Assignment.get (pairSnd z) i=true))
    (h : ∀ b, (fun z => F z b)∈FP) :
    (fun z => F z (Assignment.get (pairSnd z) i))∈FP := by
  refine mem_FP_of_eq (f.ite_mem_FP (h true) (h false)) fun z => ?_
  cases Assignment.get (pairSnd z) i <;> simp
theorem universal :
    (fun z => handler (pairSnd z) (pairFst z))∈FP := by
  have k (i : ℕ) : FPPred (fun z => Assignment.get (pairSnd z) i=true) :=
    FPPred.getBit pairSnd_mem_FP (UnaryFn.const i)
  unfold handler
  let A := fun i z => Assignment.get (pairSnd z) i
  refine branch (F:=fun z a => send a (A 1 z) (A 2 z) (A 3 z) (A 4 z) (A 5 z) (pairFst z))
    (k 0) (fun a => ?_)
  refine branch (F:=fun z b => send a b (A 2 z) (A 3 z) (A 4 z) (A 5 z) (pairFst z))
    (k 1) (fun b => ?_)
  refine branch (F:=fun z c => send a b c (A 3 z) (A 4 z) (A 5 z) (pairFst z))
    (k 2) (fun c => ?_)
  refine branch (F:=fun z d => send a b c d (A 4 z) (A 5 z) (pairFst z)) (k 3) (fun d => ?_)
  refine branch (F:=fun z e => send a b c d e (A 5 z) (pairFst z)) (k 4) (fun e => ?_)
  exact branch (F:=fun z f => send a b c d e f (pairFst z)) (k 5) fun f =>
    mem_FP_comp pairFst_mem_FP (send_fp _ _ _ _ _ _)

end
end KnotRoundTrip.Next.Shore.Apex.Gate
