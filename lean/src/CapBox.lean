import CapTravel

/-! All real observations. A missing value in a unary marginal
forces the opposite endpoint; S is independently observable.
The projected base is exactly a rectangular box. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

open Fold (L)
def box (z : W) : Set Space :=
  {p | unit p ∧ (∀ i, N z < i → p i=0) ∧
    ∀ i<N z, (observed z i false ∨ p i=1) ∧ (observed z i true ∨ p i=0)}

theorem base_point (h : unit p) (c : ∀ a, corner p a → legal z a) :
    display z p∈box z := by
  refine ⟨fun i => ?_,fun i k => ?_,fun i k => ?_⟩
  · rw [display];split <;> first | exact h _ | split <;> first | exact h _ | exact ⟨le_rfl,zero_le_one⟩
  · simp [display,not_lt_of_ge k.le,k.ne']
  rw [display,ite_eq_left k]
  constructor
  · by_cases e : p i=1
    · exact .inr e
    have r := c _ (corner_of p (fun _ => False)) i k
    simp only [co,ite_false,decide_eq_false e] at r
    exact .inl r
  by_cases e : p i=0
  · exact .inr e
  have r := c _ (corner_of p (fun _ => True)) i k
  simp only [co,ite_true,decide_eq_true e] at r
  exact .inl r

theorem inside_box (h : p∈cube (form d z)) : display z p∈box z :=
  base_point h.1 (fun a g => ((meaning _ _ _).mp (h.2 a g).2).1)
theorem old_box (h : p∈cube (Expand.form d z)) : display z p∈box z :=
  base_point h.1 (fun a g => ((Expand.iff_solution _ _ _).mp (h.2 a g).2).1)

theorem convex (h : p∈box z) (k : q∈box z) (t : I) : line p q t∈box z := by
  obtain ⟨l,b⟩ := along h.1 k.1 t
  have forced (i : ℕ) {c : ℝ} (s : p i=c) (v : q i=c) : line p q t i=c :=
    (b i (s.trans v.symm)).trans s
  refine ⟨l,fun i a => forced _ (h.2.1 _ a) (k.2.1 _ a),fun i a => ⟨?_,?_⟩⟩
  · exact or_iff_not_imp_left.mpr fun n =>
      forced _ ((h.2.2 i a).1.resolve_left n) ((k.2.2 i a).1.resolve_left n)
  exact or_iff_not_imp_left.mpr fun n =>
    forced _ ((h.2.2 i a).2.resolve_left n) ((k.2.2 i a).2.resolve_left n)

def roof (d : Bool) (z : W) (p : Space) : Space := fun i =>
  if i<N z then p i else if i=N z then draw (goal d z) i else
  if i=3+N z then p (N z) else if 4+N z ≤ i ∧ i<L z then 1 else 0

theorem roof_c (d : Bool) (z : W) : Continuous (roof d z) := by
  apply continuous_pi;intro i;unfold roof
  split_ifs <;> first | exact continuous_apply _ | exact continuous_const
theorem roof_unit (h : unit p) (d : Bool) (z : W) : unit (roof d z p) := by
  intro i
  rw [roof]
  split
  · exact h _
  split
  · simp [draw];split <;> simp
  split
  · exact h _
  split <;> simp

theorem projected (h : p∈box z) (d : Bool) : display z (roof d z p)=p := by
  funext i
  by_cases l : i<N z
  · rw [display,ite_eq_left l,roof,ite_eq_left l]
  rw [display,ite_eq_right l]
  by_cases e : i=N z
  · subst i;rw [ite_eq_left rfl,roof,ite_eq_right (by omega : ¬3+N z<N z),
      ite_eq_right (by omega : 3+N z≠N z),ite_eq_left rfl]
  rw [ite_eq_right e];exact (h.2.1 _ (by omega)).symm
end
end KnotRoundTrip.Next.Overall.Cap
