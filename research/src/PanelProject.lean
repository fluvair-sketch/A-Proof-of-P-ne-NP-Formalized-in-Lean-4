import PanelSimplex

/-! Normalize the three OR variables. In strict mode a forbidden data triple prevents all three normalized coordinates from being positive. In the other cases there is no missing face. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
open unitInterval
open scoped ContinuousMap
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}
    {p q : Space n m} {u v : Port n m}

abbrev X (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) := ↥(body L H e s)
def total (p : Space n m) := mass (fun j => p (flag j))
def normalize (p : Space n m) : Triple := fun j => p (flag j)/total p
theorem scale (x : p∈body L H e s) : 0<total p ∧ total p≤3 := by
  have a := x.1 (flag 0)
  have b := x.1 (flag 1)
  have c := x.1 (flag 2)
  unfold total mass
  obtain ⟨j,g⟩ := (inspect x).2.2
  fin_cases j <;> dsimp at g <;> constructor <;> linarith
theorem up (x : p∈body L H e s) {j : Lane} (t : p (flag j)≠0)
    (v : j≠2 ∨ s=true) :
    p (feed j)=1 ∧ p (via j (L (atLane e j)).1)=1 ∧ p (data (atLane e j))=1 := by
  obtain ⟨⟨A,B,C,F⟩,_⟩ := inspect x
  have a := A j t
  have b : p (feed j)=1 := by
    fin_cases j
    · exact a
    · exact a
    · exact B (v.resolve_left (fun h => h rfl)) (show p (bit 5)≠0 by change p (bit 5)=1 at a; rw [a];exact one_ne_zero)
  have d := C j (show p (feed j)≠0 by rw [b];exact one_ne_zero)
  exact ⟨b,d,F _ _ rfl (by rw [d];exact one_ne_zero)⟩
theorem projects (x : p∈body L H e s) : normalize p∈triangle (H e && s) := by
  have d := (scale x).1
  refine ⟨fun i => div_nonneg (x.1 _).1 d.le,?_,?_⟩
  · simp only [mass,normalize,←add_div]
    exact div_self d.ne'
  intro h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  by_contra! g
  apply (inspect x).2.1.2.2 e a
  intro j
  have u : p (flag j)≠0 := fun k => g j (by simp [normalize,k])
  rw [(up x u (.inr b)).2.2];exact one_ne_zero
def frontMap (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    C(X L H e s,D (H e && s)) := by
  refine ⟨fun x => ⟨normalize x.val,projects x.2⟩,?_⟩
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have h (i : Lane) : Continuous (fun x : X L H e s => x.val (flag i)) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (h j).div (((h 0).add (h 1)).add (h 2)) (fun x => (scale x.2).1.ne')

theorem boundary (x : p∈body L H e s) {j : Lane} (g : p (flag j)=1) :
    1/3≤normalize p j := by
  rw [normalize,g,div_le_div_iff₀ (by norm_num : (0:ℝ)<3) (scale x).1]
  simpa only [one_mul] using (scale x).2
theorem zero_flag  {j : Lane} (g : p (flag j)=0) :
    normalize p j=0 := by rw [normalize,g,zero_div]

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
