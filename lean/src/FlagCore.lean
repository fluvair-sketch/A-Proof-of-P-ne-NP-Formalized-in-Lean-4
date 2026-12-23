import CubeGeometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite graph specified by forbidden pairs. The normalized
nonnegative vectors with clique support realize the flag complex.
The first vertex has index 0. No graph-connectivity assumption. -/
namespace KnotRoundTrip.Next.Flags
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section

structure Graph where
  size : ℕ
  pos : 0<size
  exclude : ℕ → ℕ → Bool
  loop : ∀ i, exclude i i=false

variable {G : Graph} {u v x y : Space} {i j k : ℕ}

def unit (r : ℝ) := 0≤r ∧ r≤1
def fits (G : Graph) (x : Space) :=
  (∀ i, unit (x i)) ∧ ∀ i, G.size ≤ i → x i=0
def compatible (G : Graph) (x : Space) :=
  ∀ i, i<G.size → ∀ j, j<G.size → G.exclude i j=true → x i=0 ∨ x j=0
def face (G : Graph) (x : Space) := fits G x ∧ compatible G x
def crown (G : Graph) := {x : Space | face G x ∧ ∃ i < G.size, x i=1}

def slack (G : Graph) (x y : Space) :=
  fits G y ∧ ∀ i, i<G.size → y i=0 ∨ x i=1 ∨ y (i+1)=1
def model (G : Graph) := {p : Space×Space | face G p.1 ∧ slack G p.1 p.2}
def high (G : Graph) := {p : Space×Space | p∈model G ∧ p.2 0=1}

def base : Space := fun i => if i=0 then 1 else 0

theorem base_face (G : Graph) : base∈crown G := by
  refine ⟨⟨⟨fun i => ?_,fun i h => ite_eq_right (by have := G.pos;omega)⟩,?_⟩,0,G.pos,rfl⟩
  · unfold base unit;split <;> simp
  intro i _ j _ b
  by_cases q : i=0
  · subst i
    exact .inr (ite_eq_right (by intro e;rw [e,G.loop] at b;contradiction))
  exact .inl (ite_eq_right q)

theorem base_high (G : Graph) : (base,base)∈high G := by
  have a := (base_face G).1
  refine ⟨⟨a,a.1,fun i _ => ?_⟩,rfl⟩
  by_cases e : i=0
  · exact .inr (.inl (ite_eq_left e))
  exact .inl (ite_eq_right e)

theorem base_low (G : Graph) : (base,0)∈model G := by
  exact ⟨(base_face G).1,⟨fun _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => rfl⟩,fun _ _ => .inl rfl⟩

theorem covers (p : slack G x y) (l : y 0=1) : ∃ i < G.size, x i=1 := by
  by_contra! h
  have e (i : ℕ) (a : i≤G.size) : y i=1 := by
    induction i with
    | zero => exact l
    | succ i ih =>
      have k := ih (by omega)
      exact ((p.2 i a).resolve_left (by rw [k];simp)).resolve_left (h _ a)
  exact (zero_ne_one : (0:ℝ)≠1) ((p.1.2 G.size le_rfl).symm.trans (e _ le_rfl))

theorem footprint {p : Space×Space} (s : p∈high G) : p.1∈crown G :=
  ⟨s.1.1,covers s.1.2 s.2⟩

def clamp (t : ℝ) := max 0 (min 1 t)
theorem bounded (t : ℝ) : unit (clamp t) :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem start {t : ℝ} (l : t≤0) : clamp t=0 :=
  max_eq_left ((min_le_right 1 t).trans l)
theorem stop {t : ℝ} (l : 1≤t) : clamp t=1 := by
  rw [clamp,min_eq_left l,max_eq_right zero_le_one]
theorem clip : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)

end
end KnotRoundTrip.Next.Flags
