import CubeGraph
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum

/-! The geometric solution space. Include a whole cubical face
exactly when *all* its corners are solutions, not just two of them.
The ambient product uses zero-extension outside the finite printed
width. No coordinate has the status of a spatial strand. -/
namespace KnotRoundTrip.Next.Chambers.Geo
open Complexity Complexity.SAT
open unitInterval
open scoped Classical
noncomputable section

abbrev Space := ℕ → ℝ
def unit (p : Space) := ∀ i, 0≤p i ∧ p i≤1
def corner (p : Space) (a : TotalAssignment) := ∀ i,
  (p i=0 → a i=false) ∧ (p i=1 → a i=true)
def cube (φ : CNF) : Set Space :=
  {p | unit p ∧ ∀ a, corner p a → vertex φ a}
def draw (a : TotalAssignment) : Space := fun i => if a i then 1 else 0
def pick (p : Space) : TotalAssignment := fun i => decide (p i=1)
def between (p q r : Space) := ∀ i, p i=q i → r i=p i

variable {p q r : Space} {φ : CNF} {a b : TotalAssignment}

theorem round (p : Space) : corner p (pick p) := by
  intro i
  constructor
  · intro e; simp [pick,e]
  intro e; simp [pick,e]

theorem finite_support (h : p∈cube φ) (i : ℕ) (l : width φ ≤ i) : p i=0 := by
  by_contra e
  let a := Function.update (pick p) i true
  have c : corner p a := by
    intro j
    by_cases u : j=i
    · subst j;exact ⟨fun h => (e h).elim,fun _ => by simp [a]⟩
    simpa only [a,Function.update_of_ne u] using round p j
  have bad := (h.2 a c).1 i l
  simp [a] at bad

theorem agree (d : corner p b) (i : ℕ) (e : p i=draw a i) : b i=a i := by
  rw [draw] at e
  cases t : a i
  · exact (d i).1 (by simpa only [t,Bool.false_eq_true,ite_false] using e)
  exact (d i).2 (by simpa only [t,ite_true] using e)

theorem include_vertex (h : vertex φ a) : draw a∈cube φ := by
  refine ⟨fun i => ?_,fun b d => ?_⟩
  · cases e : a i <;> simp [draw,e]
  have eq : b=a := funext fun i => agree d i rfl
  exact eq.symm ▸ h

def line (p q : Space) : _root_.Path p q where
  toFun := fun t i => (1-(t:ℝ))*p i+(t:ℝ)*q i
  continuous_toFun := continuous_pi fun i =>
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  source' := by funext i;simp
  target' := by funext i;simp

theorem along (u : unit p) (v : unit q) (t : I) :
    unit (line p q t) ∧ between p q (line p q t) := by
  have non : 0≤1-(t:ℝ) := sub_nonneg.mpr t.property.2
  constructor
  · intro i
    change 0≤(1-(t:ℝ))*p i+(t:ℝ)*q i ∧ (1-(t:ℝ))*p i+(t:ℝ)*q i≤1
    refine ⟨add_nonneg (mul_nonneg non (u i).1) (mul_nonneg t.property.1 (v i).1),?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (u i).2 non)
      (mul_le_mul_of_nonneg_left (v i).2 t.property.1)).trans_eq (by ring)
  intro i e
  change (1-(t:ℝ))*p i+(t:ℝ)*q i=p i
  rw [←e];ring

theorem retract (u : p∈cube φ) : JoinedIn (cube φ) p (draw (pick p)) := by
  have v := include_vertex (u.2 _ (round p))
  refine ⟨line _ _,fun t => ?_⟩
  obtain ⟨ok,mid⟩ := along u.1 v.1 t
  refine ⟨ok,fun a d => u.2 a (fun i => ?_)⟩
  constructor
  · intro e
    exact (d i).1 ((mid i (by simp [draw,pick,e])).trans e)
  intro e
  exact (d i).2 ((mid i (by simp [draw,pick,e])).trans e)

theorem edge (h : vertex φ a) (v : vertex φ b) (e : near a b) :
    JoinedIn (cube φ) (draw a) (draw b) := by
  obtain ⟨j,eq⟩ := e
  refine ⟨line _ _,fun t => ?_⟩
  obtain ⟨u,d⟩ := along (include_vertex h).1 (include_vertex v).1 t
  refine ⟨u,fun c w => ?_⟩
  have f (i : ℕ) (q : a i=b i) : c i=a i := agree w i (d i (by simp [draw,q]))
  by_cases p : c j=a j
  · have m : c=a := funext fun i => by
      by_cases z : i=j
      · exact z.symm ▸ p
      exact f i (eq i z)
    exact m.symm ▸ h
  have n : c=b := by
    funext i
    by_cases z : i=j
    · subst i
      exact (by decide : ∀ s t u : Bool, s≠t → (t=u → s=t) → s=u) _ _ _ p (f _)
    exact (f i (eq i z)).trans (eq i z)
  exact n.symm ▸ v

theorem follow (h : Path φ a b) : JoinedIn (cube φ) (draw a) (draw b) := by
  induction h with
  | step u v e => exact edge u v e
  | rev _ q => exact q.symm
  | cat _ _ i j => exact i.trans j

theorem join (h : connected φ) (v : vertex φ a) : IsPathConnected (cube φ) := by
  refine ⟨draw a,include_vertex v,fun p u => ?_⟩
  exact (follow (h _ _ v (u.2 _ (round p)))).trans (retract u).symm

end
end KnotRoundTrip.Next.Chambers.Geo
