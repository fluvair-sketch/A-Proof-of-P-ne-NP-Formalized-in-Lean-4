import OffsetPair
import OffsetPublic

/-! Sharp two-coordinate erasure in ordinary P. The same complete
input and the same formulas are kept throughout. The thresholds
apply both to the full state space and to the zero fibre, without
changing the legal words, their order or the accounting matrices. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Stars (W)
open Flags (Graph)
open Seam (formula post)
open Chambers (width vertex)
variable {P : Pins} {G : Graph} {u w : W} {d : Bool} {a b : TotalAssignment}

def result (S : Set Space) (i j : ℕ) (r : Space) :=
  (1/2≤r i ∧ 1/2≤r j → ContractibleSpace ↥(tube S r)) ∧
  (r i<1/2 ∨ r j<1/2 → Nonempty (↥(tube S r) ≃ₕ ↥S))

theorem two (G : Graph) (u : W) (v : ∀ i, 0≤r i) (k : fixes P r)
    (e : ¬P.pinned (post G u)) (f : ¬P.pinned 2)
    (l : ∀ i, i≠2 → i≠post G u → r i<1/2)
    (t : ContractibleSpace ↥(slice (formula G true u) P)) :
    result (slice (formula G false u) P) 2 (post G u) r := by
  have m := good v k (formula G false u)
  refine ⟨fun p => (equivalence m).contractibleSpace_iff.mpr
    (contract_pair ⟨p.1,p.2,l⟩ e f t),fun h => ?_⟩
  by_cases c : 1/2≤r 2
  · have j := h.resolve_left (not_lt_of_ge c)
    refine tolerance v k c (fun i a => ?_) ((before_bit G u).trans (inside_bit _ _ _))
    by_cases b : i=post G u
    · rwa [b]
    exact l _ a b
  have j := lt_of_not_ge c
  have p (i) (h : i≠post G u) : r i<1/2 := by
    by_cases b : i=2
    · rwa [b]
    exact l _ b h
  by_cases q : 1/2≤r (post G u)
  · exact tolerance v k q p (inside_bit _ _ _)
  apply intact m
  intro i
  by_cases b : i=post G u
  · rw [b];exact lt_of_not_ge q
  exact p _ b

def unpinned : Pins := ⟨fun _ => False,0⟩
def atZero (z : W) : Pins := ⟨Spot.window z,0⟩
theorem none_fixed (φ : CNF) : slice φ unpinned=cube φ := by
  ext p;simp [slice,obey,unpinned]
theorem base_zero (u : W) (p : Space) :
    obey (atZero u) p ↔ Spot.proj u p=0 := by
  constructor
  · intro h
    funext i
    rw [Spot.proj]
    split
    · exact h _ (show Spot.window u (i+Spot.cut u) from ⟨by omega,by omega⟩)
    rfl
  intro h i v
  change Spot.cut u≤ i ∧ i<Spot.cut u+Spot.n u at v
  have e := congrFun h (i-Spot.cut u)
  rw [Spot.proj,ite_eq_left (by omega : i-Spot.cut u<Spot.n u),Nat.sub_add_cancel v.1] at e
  exact e
theorem fiber_zero (d : Bool) (u : W) :
    slice (Seam.print d u) (atZero u)=Seam.fibreAt d u 0 := by
  ext p
  exact and_congr_right fun _ => base_zero u p

def position (z : W) := post (Flags.graph z) z
theorem position_fp : UnaryFn position := Seam.post_fp

theorem physical (w : W) (v : ∀ i, 0≤r i)
    (f : ∀ i, i≠2 → i≠position (Spot.Free.board w) → r i<1/2) :
    let z := Spot.Free.board w
    result (cube (Seam.print false z)) 2 (position z) r ∧
    (fixes (atZero z) r → result (Seam.fibreAt false z 0) 2 (position z) r) := by
  let z := Spot.Free.board w
  let G := Flags.graph z
  have t := Seam.topology G w
  have u : ContractibleSpace ↥(slice (formula G true z) unpinned) := by
    rw [none_fixed];exact t.2.1
  have g : ContractibleSpace ↥(slice (formula G true z) (atZero z)) := by
    have a : slice (formula G true z) (atZero z)=Seam.fibre G true w 0 := by
      ext p;exact and_congr_right fun _ => base_zero z p
    rw [a];exact t.2.2.2 _ (Flags.zero_base w) true (.inl rfl)
  constructor
  · have h := two G z v (P:=unpinned) (fun _ e => e.elim) id id f u
    rw [none_fixed] at h
    rw [Seam.marked];exact h
  intro k
  have e : ¬(atZero z).pinned (post G z) :=
    fun p => (Seam.far G z).2.not_ge (show post G z≤Spot.spare z from p.2.le)
  have a : ¬(atZero z).pinned 2 := fun p => (show 2<Spot.cut z from Spot.spacer z).not_ge p.1
  rw [←fiber_zero,Seam.marked]
  exact two G z v k e a f g

open Subdivision (Mesh carrier panel)
theorem universal :
    (∀ d, Seam.emit d∈FP) ∧ Seam.top∈FP ∧ Seam.solve∈FP ∧ UnaryFn position ∧
    ∃ C∈FP, (∀ x, Positive.compiled x (C x)) ∧
      ∀ (V : Type) [Fintype V] (K : Mesh V), let z := panel K
      Seam.observed C (Flags.record (Subdivision.graph K)) ∧
      Nonempty (↥(cube (Seam.print false z)) ≃ₕ ↥(carrier K)) ∧
      Nonempty (↥(Seam.fibreAt false z 0) ≃ₕ ↥(carrier K)) ∧
      ContractibleSpace ↥(cube (Seam.print true z)) ∧
      ∀ r : Space, (∀ i, 0≤r i) → (∀ i, i≠2 → i≠position z → r i<1/2) →
        result (cube (Seam.print false z)) 2 (position z) r ∧
        (fixes (atZero z) r → result (Seam.fibreAt false z 0) 2 (position z) r) := by
  obtain ⟨c,p,b,t⟩ := Seam.concrete
  refine ⟨Seam.fast,Seam.top_fp,Seam.fast_solve,position_fp,c,p,b,fun _ _ K => ?_⟩
  have h := Seam.universal K
  exact ⟨t _ (Flags.enough_slots _),h.1,h.2.1,h.2.2.1,fun _ => physical _⟩
end
end KnotRoundTrip.Next.Offset
