import FlagTen

/-! The old involution survives the entire family. A height
coordinate means a real CNF variable, never a separate new input. -/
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

open Spot.Ordered (move later tag lamp perm carry)
open Shores (payload span side)
open Thread (candidate)

theorem same_constraints (G : Graph) (z u : W) :
    qualifies G z (Assignment.get (move u)) ↔ qualifies G z (Assignment.get u) := by
  have m (i : ℕ) : 1≤wire G z i := by
    have := (before G z).1
    rw [wire];split <;> omega
  have f (i) : bit (Assignment.get (move u)) z i = bit (Assignment.get u) z i :=
    Lit.evalTotal_eq_of_agree_internal _ (later _ (i:=site z i)
      (Nat.le_trans (by decide : 1≤3) (row_index z i).1.le))
  simp only [qualifies,f,fun i => later u (m i)]

theorem recode (G : Graph) (z u : W) :
    ThreeSAT.Witness (text G true z) (move u) ↔ ThreeSAT.Witness (text G false z) u := by
  have s : (formula G true z).encode.length=(formula G false z).encode.length :=
    (same_length G z true).trans (same_length G z false).symm
  rw [text,text,Inside.Channel.truth (typed _ _ _),Inside.Channel.truth (typed _ _ _),s,
    Spot.Ordered.length,←CNF.evalTotal_get_internal,←CNF.evalTotal_get_internal,logic,logic,
    same_constraints,Spot.Ordered.eval,Spot.Ordered.eval,
    Spot.Ordered.tail (a:=Assignment.get (move u)) (b:=Assignment.get u)
      (fun i t => later u (by omega)) z,later u (i:=1) le_rfl]
  cases u with
  | nil =>
    exact iff_of_false (fun h => Bool.false_ne_true h.2.1.1.1)
      (fun h => Bool.false_ne_true h.2.1.1.1)
  | cons a u =>
    change _ ∧ ((_ ∧ Assignment.get (move (a::u)) 0=true) ∧ _) ∧ _ ↔
      _ ∧ ((_ ∧ a=Spot.wire (a::u)) ∧ _) ∧ _
    rw [move];cases a <;> cases Spot.wire (_::u) <;> simp [Thread.flip,Assignment.get]

theorem starts {a : W} (p : candidate (text G d z) a) (t : side a=true) :
    a=tag d (a.drop 5) := by
  have n : a≠Shores.repeated (text G d z) false := by
    intro e;rw [e,Shores.repeated_side] at t;contradiction
  have m := ((Inside.Channel.truth (typed _ _ _) _).mp (p.2.resolve_left n).2).2
  have h := ((Spot.Ordered.eval _ _ _).mp ((logic _ _ _ _).mp m).1).1
  rcases a with _|⟨b,u⟩
  · contradiction
  change b=true at t;subst b
  let a := Assignment.get (pairFst u) 0
  have e : pairFst u=a::true::(pairFst u).drop 2 := by
    have v : Assignment.get (pairFst u) 1=true := h.1
    unfold a
    generalize pairFst u=l at *
    rcases l with _|⟨r,_|⟨s,t⟩⟩
    · contradiction
    · contradiction
    change s=true at v;subst s;rfl
  obtain ⟨r,y,q⟩ := Spot.Ordered.withPrefix u a e
  have eq : a=if d then true else lamp r := by
    have w : a=if d then true else Assignment.get (pairFst u) 2 := h.2
    rw [q] at w;exact w
  rw [y]
  change true::a::a::true::true::r=tag d r
  rw [tag,eq]

theorem tagged (G : Graph) (z v : W) :
    candidate (text G false z) (tag false v) ↔ candidate (text G true z) (tag true v) := by
  have spec (d : Bool) : candidate (text G d z) (tag d v) ↔
      (tag d v).length=span (text G d z) ∧ ThreeSAT.Witness (text G d z) (payload (tag d v)) := by
    have n : tag d v≠Shores.repeated (text G d z) false := by
      intro e;have t : side (tag d v)=true := rfl
      rw [e,Shores.repeated_side] at t;contradiction
    rw [candidate,or_iff_right n,and_iff_right (show side (tag d v)=true from rfl)];rfl
  rw [spec,spec,Spot.Ordered.cross,recode,span,span,same_length,same_length]
  exact Iff.rfl

theorem send {a : W} (p : candidate (text G d z) a) : candidate (text G (!d) z) (carry (!d) a) := by
  by_cases t : side a=true
  · let r := a.drop 5
    have h : a=tag d r := starts p t
    rw [h] at p ⊢
    rw [Spot.Ordered.restored]
    cases d
    · exact (tagged G z r).mp p
    exact (tagged G z r).mpr p
  have e := p.2.resolve_right (fun v => t v.1)
  have k : a=Shores.repeated (text G (!d) z) false := by
    rw [e,Shores.repeated,Shores.repeated,span,span,same_length,same_length]
  rw [carry,ite_eq_right t]
  exact k.symm ▸ Thread.fallback _

end
end KnotRoundTrip.Next.Flags
