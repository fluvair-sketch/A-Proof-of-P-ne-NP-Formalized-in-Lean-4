import JointElevator

/-! A single quantifier-ordered endpoint. The view contains the entire
public board. Tests of witness validity and candidate order in its two
formats are compared by the stated FP bijections. Threshold answers,
returned packets, measured slots and charges are compared literally,
without relabelling. It does not contain a tag naming a presentation or
its three header clauses. The program has access to its own input. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (candidate best)
open Shores (side span)
open scoped Classical
noncomputable section

def swapRaw (a : W) := if side a then perm a else a

theorem perm_side (a : W) : side (perm a)=side a := by
  rcases a with _|⟨x,_|⟨b,_|⟨c,r⟩⟩⟩
  · rfl
  · rfl
  · rfl
  rw [perm];split <;> rfl
theorem involutive : Function.Involutive swapRaw := by
  intro a
  by_cases e : side a=true <;> simp [swapRaw,e,perm_side,invol a]
theorem swap_fp : swapRaw∈FP :=
  (Shores.side_fp id_mem_FP).ite_mem_FP perm_fp id_mem_FP

theorem on_legal {z a : W} {d : Bool} (p : candidate (code d z) a) :
    swapRaw a=carry (!d) a := by
  by_cases h : side a=true
  · rw [swapRaw,ite_eq_left h];exact (valid p h).1
  rw [swapRaw,carry,ite_eq_right h,ite_eq_right h]

theorem same_candidates (z a : W) :
    candidate (code true z) (swapRaw a) ↔ candidate (code false z) a := by
  have f {b d} (p : candidate (code d z) b) : candidate (code (!d) z) (swapRaw b) := by
    rw [on_legal p];exact (send p).1
  refine ⟨fun p => ?_,fun p => f p⟩
  have h := f p
  rwa [involutive a] at h

/-- The table itself is the only problem input of the central procedure.
This is a view of the indicated observations, not an equivalence of
the raw printed formulas or of their ambient cubical geometry. -/
structure View where
  board : W
  width : ℕ
  addresses : W → Prop
  comparisons : W → W → Prop
  witness : W → Prop
  image : W → W
  cut : W → K15Board.W → Prop
  threshold : W → Prop
  output : W → W
  peak : W
  missing : W → Prop
  slots : Bool → Bool → Finset (W × Bool)
  price0 : ℕ
  price9 : ℕ
  bills : ℕ × ℕ

def observe (g c : W → W) (d : Bool) (z : W) : View :=
  let x := code d z
  let a : W → W := if d then swapRaw else id
  let w : W → W := if d then move else id
  { board := z
    width := x.length
    addresses := fun t => candidate x (a t)
    comparisons := fun i j => candidate x (a i) ∧ candidate x (a j) ∧ a i≤a j
    witness := fun t => ThreeSAT.Witness x (w t)
    image := fun t => forget z (w t)
    cut := fun t => k15 (w t)
    threshold := Positive.yes x
    output := fun t => reply crown (pair x t)
    peak := crown x
    missing := Reverse.missing (atZ 9 z) x
    slots := Reverse.slots (atZ 9 z) x (c x)
    price0 := Plain.price x (g x) (gate 0 z)
    price9 := Plain.price x (g x) (gate 9 z)
    bills := charges (reply crown) x }

variable {g c : W → W} {w : W}

theorem identical (b : ∀ x, Thread.Built x (g x)) (p : ∀ x, Positive.compiled x (c x))
    (l : 8≤w.length) :
    let z := Free.board w
    observe g c false z = observe g c true z := by
  let z := Free.board w
  have h (d) : Data g c z d := certify b p l d
  have addr : (fun t => candidate (code true z) (swapRaw t))=candidate (code false z) :=
    funext fun i => propext (same_candidates z i)
  have cmp : (fun i j => candidate (code true z) (swapRaw i) ∧
      candidate (code true z) (swapRaw j) ∧ swapRaw i≤swapRaw j) =
      (fun i j => candidate (code false z) i ∧ candidate (code false z) j ∧ i≤j) := by
    funext i j;apply propext
    rw [same_candidates,same_candidates]
    refine and_congr_right fun v => and_congr_right fun t => ?_
    rw [on_legal v,on_legal t];exact reflect_order v t
  have wit : (fun t => ThreeSAT.Witness (code true z) (move t))=ThreeSAT.Witness (code false z) :=
    funext fun t => propext (transformed _ _)
  have proj : (fun t => forget z (move t))=forget z := funext fun t => (listed _ _).1
  have obs : (fun t => k15 (move t))=k15 := funext fun t => funext fun u =>
    propext ((listed z t).2 u)
  have truth : Positive.yes (code false z)=Positive.yes (code true z) :=
    funext fun t => propext (all_inputs (Free.yes _) t)
  have out (d) : (fun t => reply crown (pair (code d z) t))=(fun t => center crown (pair z t)) :=
    funext fun t => ((h d).all_queries t).1.symm
  have miss (d) : Reverse.missing (atZ 9 z) (code d z)=(fun a => a=name z 0) :=
    funext fun a => propext ((h d).one a)
  have sets (d) : Reverse.slots (atZ 9 z) (code d z) (c (code d z))=expected 9 z :=
    funext fun i => funext fun j => (h d).slots i j
  change observe g c false z = observe g c true z
  simp only [observe,Bool.false_eq_true,ite_true,ite_false,id_eq]
  rw [addr,cmp,wit,proj,obs,truth,out,out,miss,miss,sets,sets,(h _).minimum,(h _).minimum,
    (h _).nineteen,(h _).nineteen,(h _).bills,(h _).bills,unchanged_top true,len,len]

theorem not_determined (b : ∀ x, Thread.Built x (g x))
    (p : ∀ x, Positive.compiled x (c x)) (l : 8≤w.length) :
    ¬∃ J : View → Prop, ∀ d, J (observe g c d (Free.board w)) ↔ shrinks d (Free.board w) := by
  rintro ⟨J,t⟩
  have no := (two_returns w).2.1
  apply no
  apply (t false).mp
  have h : observe g c false (Free.board w) = observe g c true (Free.board w) := identical b p l
  rw [h]
  exact (t true).mpr (two_returns w).2.2

end
end KnotRoundTrip.Next.Spot.Ordered
