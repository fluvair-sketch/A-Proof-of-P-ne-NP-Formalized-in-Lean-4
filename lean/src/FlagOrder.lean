import FlagMove

/-! Keep the zero fallback fixed, even off domain. All real
positive candidates, including both stopping delimiters and every
unused bit, go through the original seven-bit local permutation. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

open Spot.Ordered (tag perm carry)
open Shores (side span payload)
open Thread (candidate)

def exchange (a : W) := if side a then perm a else a

theorem quick : exchange∈FP :=
  (Shores.side_fp id_mem_FP).ite_mem_FP Spot.Ordered.perm_fp id_mem_FP

theorem first_kept (a : W) : side (perm a)=side a := by
  rcases a with _|⟨b,_|⟨c,_|⟨d,v⟩⟩⟩ <;> first | rfl | rw [perm]; split <;> rfl
theorem state_kept (a : W) : side (exchange a)=side a := by
  rw [exchange];split
  · exact first_kept _
  rfl
theorem undo : Function.Involutive exchange := by
  intro v
  rw [exchange,state_kept,exchange]
  split
  · exact Spot.Ordered.invol v
  rfl
theorem width_kept (a : W) : (exchange a).length=a.length := by
  rw [exchange];split
  · exact Spot.Ordered.length_perm _
  rfl

theorem move_at {v : W} (p : candidate (text G d z) v) : exchange v=carry (!d) v := by
  cases h : side v
  · rw [exchange,carry,h];rfl
  let r := v.drop 5
  have e : v=tag d r := starts p h
  rw [exchange,ite_eq_left h,e,Spot.Ordered.restored,Spot.Ordered.tag_flip]

theorem correspondence (G : Graph) (d : Bool) (z v : W) :
    candidate (text G d z) v ↔ candidate (text G (!d) z) (exchange v) := by
  have f {b : Bool} {u : W} (p : candidate (text G b z) u) :
      candidate (text G (!b) z) (exchange u) := by rw [move_at p];exact send p
  refine ⟨f,fun p => ?_⟩
  have e := f p
  rwa [undo,Bool.not_not] at e

theorem order {u v : W} (a : candidate (text G d z) u) (b : candidate (text G d z) v) :
    exchange u≤exchange v ↔ u≤v := by
  have len (x : W) (r : candidate (text G d z) x) : 0<x.length := by rw [r.1,span];omega
  have s := (state_kept u)
  have t := (state_kept v)
  cases l : side u <;> cases r : side v
  · simp [exchange,l,r]
  · exact iff_of_true (Thread.preferred (s.trans l) (t.trans r)
      (by rw [width_kept];exact len _ a)).le (Thread.preferred l r (len _ a)).le
  · exact iff_of_false (not_le_of_gt (Thread.preferred (t.trans r) (s.trans l)
      (by rw [width_kept];exact len _ b))) (not_le_of_gt (Thread.preferred r l (len _ b)))
  let i := u.drop 5
  let j := v.drop 5
  have e : u=tag d i := starts a l
  have f : v=tag d j := starts b r
  rw [move_at a,move_at b,e,f,Spot.Ordered.restored,Spot.Ordered.restored,
    Spot.Ordered.ordered,Spot.Ordered.ordered]

theorem payment (G : Graph) (d : Bool) (z v : W) :
    let x := text G d z
    let y := text G (!d) z
    Positive.witness x (Positive.Lap.probe x) v ↔
    Positive.witness y (Positive.Lap.probe y) (perm v) := by
  have f (b : Bool) (u : W) :
      let x := text G b z
      let y := text G (!b) z
      Positive.witness x (Positive.Lap.probe x) u →
      Positive.witness y (Positive.Lap.probe y) (perm u) := by
    dsimp only
    intro h
    have s := ((Spot.at_probe _ _).mp h).2.1
    have c := (correspondence G b z u).mp h.2.1
    rw [exchange,ite_eq_left s] at c
    have t := (first_kept u).trans s
    have n : perm u≠Shores.repeated (text G (!b) z) false := by
      intro e;rw [e,Shores.repeated_side] at t;contradiction
    exact (Spot.at_probe _ _).mpr ⟨c.1,t,(c.2.resolve_left n).2⟩
  refine ⟨f d v,fun h => ?_⟩
  have k := f (!d) _ h
  rwa [Bool.not_not,Spot.Ordered.invol] at k

theorem same_ten (z : W) (i : ℕ) : perm (name z i)=name z i ∧ exchange (name z i)=name z i := by
  have t (v : W) : perm (Shape.encode (span (emit false z)) (true::true::true::v))=
      Shape.encode (span (emit false z)) (true::true::true::v) := by
    simp only [Shape.encode,doubleBits_cons,List.cons_append];rfl
  have h : perm (name z i)=name z i := by cases i with
    | zero => exact t []
    | succ i => exact t _
  exact ⟨h,by rw [exchange,h,ite_self]⟩

end
end KnotRoundTrip.Next.Flags
