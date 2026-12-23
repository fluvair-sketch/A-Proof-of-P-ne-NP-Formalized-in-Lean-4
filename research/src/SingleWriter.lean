import SingleWitness

/-! A constant-length visible query names a slot. All 39
common positions have certificates in both slices differing in
one raw witness bit. The upper fortieth has an easy uniform ticket. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

theorem issued_fp (b : Bool) (v : TotalAssignment) (n : ℕ)
    (h : ∀ i≥n, v i=d) : (fun z => issue z b v)∈FP := by
  have g (i) (u : n+1 ≤ i) : pad b v i=d := by
    cases i
    · omega
    next i => exact h _ (by omega)
  have j := Overall.size_fp.comp pairFst_mem_FP
  have i := UnaryFn.index
  have f := (FPPred.getBit (mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp true)) i).not
  have r := Gate.padded (i.sub j) (n+1) (pad b v) g
  have k : FPPred (fun x => join (pairFst x) (Overall.best (pairFst x)) b v (pairSnd x).length=true) := by
    refine (Fence.branch (FPPred.lt i j) f r).of_iff fun z => ?_
    split
    · next t => simp [join,Overall.Expand.join,t,Overall.best,Assignment.get]
    next t => simp [join,Overall.Expand.join,t]
  have l : UnaryFn size := (UnaryFn.length fast).add (UnaryFn.const 1)
  unfold issue encode Assignment.ofFn
  apply bitwise_mem_FP l.mem_FP k.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  cases join z (Overall.best z) b v i <;> rfl

theorem high_fp : (fun z => issue z true high)∈FP := by
  apply issued_fp (d:=true) _ _ 9
  intro i g;obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' g;rfl

def raw (s t h x y l : Bool) :=
  if Gate.slot s t h x y l=Gate.slot false true true false false true then Gate.extra
  else Gate.payload s t h x y l
theorem raw_ok (v : occupied true s t h x y l) (z : Bits) (b : Bool) :
    safe z b (raw s t h x y l) ∧ marks (raw s t h x y l) s t h x y l := by
  have u := (actual _ _ _ _ _ _ _).mp v
  unfold raw
  split
  · next e =>
    simp [Gate.slot] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    exact ⟨⟨by simp [enabled,Gate.extra],(Gate.extra_ok z false).2⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  next k =>
    have h₀ : Gate.shared t h x y l := by
      refine ⟨⟨u.1,u.2.1⟩,?_⟩
      rintro ⟨e,f,r⟩
      have c : s=false := Bool.eq_false_iff.mpr (fun x => u.2.2 e f rfl x r)
      exact k (by rw [c,r,e,u.1 e,u.2.1 e,f])
    have w := Gate.valid h₀ s false false z
    exact ⟨⟨⟨w.1.1,w.1.2.1,w.1.2.2.1,fun _ x => x,fun _ y => y⟩,w.2⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def ticket (s t h x y l b : Bool) (z : Bits) := issue z b (raw s t h x y l)
theorem ticket_fp (s t h x y l b : Bool) : ticket s t h x y l b∈FP := by
  unfold ticket raw
  split
  · apply issued_fp (d:=true) _ _ 9
    intro i g;obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' g;rfl
  apply issued_fp (d:=!t) _ _ 9
  intro i g;obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' g;rfl

theorem yes (g : Overall.clean z) (v : occupied true s t h x y l) (b : Bool) :
    verified z b s t h x y l (ticket s t h x y l b z) :=
  deliver g (raw_ok v z b).1 (raw_ok v z b).2

theorem equal_away (u : TotalAssignment) (z : Bits) {i : ℕ} (e : i≠Overall.N z) :
    Assignment.get (issue z true u) i=Assignment.get (issue z false u) i := by
  by_cases k : i<size z
  · rw [issue,issue,encode,encode,Assignment.ofFn_get _ k,Assignment.ofFn_get _ k]
    unfold join Overall.Expand.join
    split
    · rfl
    cases y : i-Overall.N z with
    | zero => omega
    | succ => rfl
  have a (b) : (issue z b u).length≤ i :=
    le_trans (Assignment.ofFn_length _ _).le (le_of_not_gt k)
  simp only [Assignment.get,List.getElem?_eq_none (a true),List.getElem?_eq_none (a false)]

end
end KnotRoundTrip.Next.Shore.Apex.Single
