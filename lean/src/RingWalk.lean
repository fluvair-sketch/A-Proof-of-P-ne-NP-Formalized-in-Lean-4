import RingCross

/-!
The order σ is arbitrary, subject only to a single orbit on the
four demand positions. There is no initial time or preferred side.
The sheet label may change at each position. The accumulated change
may be trivial while an intermediate positive fibre has been lost.
-/
namespace Elevator.Circuit
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Policy := Port → Bool
def cycle (σ : Port → Port) := ∀ u v, ∃ n : ℕ, σ^[n] u=v
def square (z : Port) : Port := (z.2,!z.1)
def clockwise (z : Port) : Port := (!z.2,z.1)
def common (d : Policy) := ∃ b, ∀ z, d z=b
def area (G : W → W) (y a : W) (d : Policy) :=
  ∀ z∈ports y a, Stars.live (G y) (key a (d z) z)
def kept (G : W → W) (y a : W) (σ : Port → Port) (d : Policy) :=
  ∀ z∈ports y a, ∀ n : ℕ, Stars.live (G y) (key a (d (σ^[n] z)) z)
def along (σ : Port → Port) (d : Policy) (z : Port) : ℕ → W → W
  | 0 => id
  | n+1 => fun t => sheet (d (σ^[n] z)) (d (σ^[n+1] z)) (along σ d z n t)

theorem cycles : cycle square ∧ cycle clockwise ∧
    (∀ z, square^[4] z=z ∧ clockwise^[4] z=z ∧ square (clockwise z)=z) := by
  have four (σ : Port → Port) (p : ∀ u v, u=v ∨ σ u=v ∨ σ (σ u)=v ∨ σ (σ (σ u))=v) :
      cycle σ := by
    intro u v
    rcases p u v with e|e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
    · exact ⟨3,e⟩
  exact ⟨four _ (by decide),four _ (by decide),by decide⟩

theorem telescope (a b c : Bool) (t : W) :
    sheet b c (sheet a b t)=sheet a c t := by
  cases a <;> cases b <;> cases c <;> simp [sheet,Thread.twice]

theorem total (σ : Port → Port) (d : Policy) (z : Port) (n : ℕ) (t : W) :
    along σ d z n t=sheet (d z) (d (σ^[n] z)) t := by
  induction n with
  | zero => simp [along,sheet]
  | succ n ih => simp only [along,ih,telescope]

theorem back {σ : Port → Port} (d : Policy) {z : Port} {n : ℕ}
    (closes : σ^[n] z=z) : along σ d z n=id := by
  funext t
  rw [total,closes,sheet,ite_eq_left rfl]

theorem first_change {σ : Port → Port} {d : Policy} {u v : Port} {b : Bool}
    (c : cycle σ) (start : d u=b) (finish : d v=(!b)) :
    ∃ n, (∀ i≤n, d (σ^[i] u)=b) ∧ d (σ^[n+1] u)=(!b) := by
  obtain ⟨j,h⟩ := c u v
  have some : ∃ k, d (σ^[k] u)≠b :=
    ⟨j,by rw [h,finish];cases b <;> decide⟩
  let k := Nat.find some
  have hit : d (σ^[k] u)≠b := Nat.find_spec some
  have pos : 0<k := by
    by_contra! le
    rw [show k=0 by omega,Function.iterate_zero_apply] at hit
    exact hit start
  refine ⟨k-1,fun i small => ?_,?_⟩
  · by_contra diff
    have high : k ≤ i := Nat.find_min' some diff
    omega
  · rw [Nat.sub_add_cancel pos]
    exact (by decide : ∀ p q : Bool, p≠q → p=(!q)) _ _ hit

theorem nonconstant {d : Policy} (h : ¬common d) (b : Bool) : ∃ u, d u=b := by
  by_contra! none
  exact h ⟨!b,fun z => (by decide : ∀ r s : Bool, r≠s → r=(!s)) _ _ (none z)⟩

variable {G : W → W} {y a : W} {σ : Port → Port} (g : Compile G) (s : Static.valid y a)
include g s

/-- The dichotomy for a two-sided address. For a nonconstant
assignment both directed boundaries occur, for any choice of cut. -/
theorem branches (t : twoSides y a) (c : cycle σ) (d : Policy) :
    (common d ∧ ∃! z, ¬Stars.live (G y) (key a (d z) z)) ∨
    (¬common d ∧ ∀ b : Bool, ∃ u, d u=b ∧ d (σ u)=(!b) ∧
      Thread.escapes (G y) (sheet (d u) (d (σ u))) (key a b (diagPort b))) := by
  by_cases h : common d
  · left
    refine ⟨h,?_⟩
    obtain ⟨b,p⟩ := h
    simp_rw [p]
    exact (one_side g s t b).2.2
  · right
    refine ⟨h,fun b => ?_⟩
    obtain ⟨u,hu⟩ := nonconstant h b
    obtain ⟨v,hv⟩ := nonconstant h (!b)
    obtain ⟨n,before,after⟩ := first_change c hu hv
    have switch : d (σ (σ^[n] u))=(!b) := by rwa [Function.iterate_succ_apply'] at after
    refine ⟨_,before n le_rfl,switch,?_⟩
    rw [before n le_rfl,switch]
    exact (step_iff g s t _ _ _).mpr ⟨by cases b <;> decide,rfl⟩

/-- If every position is served in isolation, the lost fibre can
be chosen from the original successful diagonal position itself.
It stays live until the first change. The same payload is followed. -/
theorem selected (t : twoSides y a) (c : cycle σ) {d : Policy} (p : area G y a d)
    (b : Bool) :
    let z := diagPort b
    ∃ n, (∀ i≤n, along σ d z i (key a b z)=key a b z ∧
          Stars.live (G y) (along σ d z i (key a b z))) ∧
      along σ d z (n+1) (key a b z)=key a (!b) z ∧
      Thread.escapes (G y) (along σ d z (n+1)) (key a b z) := by
  intro z
  have forced (r : Bool) : d (diagPort r)=r :=
    ((diagonal g s _ _).mp (p _ ((one_side g s t r).1 _))).2
  obtain ⟨n,prior,h⟩ := first_change c (forced b) (forced (!b))
  have orig : Stars.live (G y) (key a b z) :=
    (diagonal g s _ _).mpr ⟨t b,rfl⟩
  have E (i : ℕ) : along σ d z i (key a b z)=key a (d (σ^[i] z)) z := by
    rw [total,show d z=b from forced b,action]
  have late : along σ d z (n+1) (key a b z)=key a (!b) z := by rw [E,h]
  refine ⟨n,fun i le => ?_,late,orig,?_⟩
  · rw [E,prior i le];exact ⟨rfl,orig⟩
  · rw [late]
    exact fun yes => (by decide : ∀ x : Bool, (!x)≠x) b ((diagonal g s _ _).mp yes).2

theorem coherent (c : cycle σ) :
    completeAt y a ↔ ∃ d, kept G y a σ d := by
  constructor
  · intro pass
    obtain ⟨b,live,all⟩ := (at_address s).2.2.mp pass
    exact ⟨fun _ => b,fun z p _ => (physical g s _ _).mpr ⟨live,all _ p⟩⟩
  · rintro ⟨d,h⟩
    apply (at_address s).2.2.mpr
    let z := diagPort false
    have legal : z∈ports y a :=
      (supported g s z).mpr ⟨false,(diagonal g s _ _).mpr ⟨base_seen s,rfl⟩⟩
    have hz : Stars.live (G y) (key a (d z) z) := h z legal 0
    refine ⟨d z,((physical g s _ _).mp hz).1,fun u live => ?_⟩
    obtain ⟨n,e⟩ := c u z
    have ok := h u live n
    rw [e] at ok
    exact ((physical g s _ _).mp ok).2

end
end Elevator.Circuit
#print axioms Elevator.Circuit.back
#print axioms Elevator.Circuit.branches
#print axioms Elevator.Circuit.selected
#print axioms Elevator.Circuit.coherent
