import OrderBoard

/-! The previous real cubical classifications transfer exactly.
This uses a genuine ambient homeomorphism in each case, not a new
interpretation of which subsets form cubical faces. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers.Geo (Space unit corner cube draw)
open scoped Classical
noncomputable section

def motion (d : Bool) (p : Space) : Space := fun i =>
  if flipAt d i then 1-p i else p i
def before (d : Bool) (z : W) (y : Space) :=
  {p | p∈cube (old d z) ∧ proj z p=y}
def after (d : Bool) (z : W) (y : Space) :=
  {p | p∈cube (print d z) ∧ proj z p=y}

theorem reverse (d : Bool) : Function.Involutive (motion d) := by
  intro p;funext i
  unfold motion
  by_cases e : flipAt d i <;> simp [e]
theorem continuous (d : Bool) : Continuous (motion d) := by
  refine continuous_pi fun i => ?_
  by_cases e : flipAt d i
  · simp only [motion,ite_eq_left e]
    exact continuous_const.sub (continuous_apply i)
  simp only [motion,ite_eq_right e];exact continuous_apply i

theorem corner_map (d : Bool) {p : Space} {a : TotalAssignment}
    (c : corner p a) : corner (motion d p) (reflect d a) := by
  intro i
  by_cases e : flipAt d i
  · simp only [motion,reflect,ite_eq_left e]
    constructor
    · intro t;rw [(c i).2 (by linarith)];rfl
    intro t;rw [(c i).1 (by linarith)];rfl
  simpa only [motion,reflect,ite_eq_right e] using c i

theorem unit_map (d : Bool) {p : Space} (h : unit p) : unit (motion d p) := by
  intro i
  rw [motion];split
  · exact ⟨sub_nonneg.mpr (h i).2,sub_le_self _ (h i).1⟩
  exact h i

theorem equivalent (d : Bool) (z : W) (p : Space) :
    motion d p∈cube (print d z) ↔ p∈cube (old d z) := by
  constructor
  · intro v
    have u := unit_map d v.1
    rw [reverse d p] at u
    exact ⟨u,fun a c => (either d z _).mp (v.2 _ (corner_map d c))⟩
  intro v
  refine ⟨unit_map d v.1,fun a c => ?_⟩
  have u := corner_map d c
  rw [reverse d p] at u
  have h := (either d z _).mpr (v.2 _ u)
  rwa [undo d a] at h

theorem unchanged (d : Bool) (z : W) (p : Space) :
    proj z (motion d p)=proj z p := by
  funext i
  have t : ¬flipAt d (i+cut z) := by have := spacer z;unfold flipAt;omega
  simp only [proj,motion,ite_eq_right t]

theorem carried (d : Bool) (z : W) (y : Space) :
    motion d '' before d z y=after d z y ∧ motion d '' after d z y=before d z y := by
  have e (p : Space) : motion d p∈after d z y ↔ p∈before d z y := by
    simp only [before,after,Set.mem_ofPred_eq,equivalent,unchanged]
  have t (p : Space) : motion d p∈before d z y ↔ p∈after d z y :=
    (e (motion d p)).symm.trans (by rw [reverse d p])
  constructor
  · ext p;exact ⟨fun ⟨w,u,v⟩ => v ▸ (e w).mpr u,fun h => ⟨_,(t _).mpr h,reverse _ _⟩⟩
  ext p;exact ⟨fun ⟨w,u,v⟩ => v ▸ (t w).mpr u,fun h => ⟨_,(e _).mpr h,reverse _ _⟩⟩

theorem same (d : Bool) (z : W) (y : Space) :
    (IsConnected (after d z y) ↔ IsConnected (before d z y)) ∧
    (IsPathConnected (after d z y) ↔ IsPathConnected (before d z y)) := by
  obtain ⟨l,r⟩ := carried d z y
  exact ⟨⟨fun h => r ▸ h.image _ (continuous d).continuousOn,
    fun h => l ▸ h.image _ (continuous d).continuousOn⟩,
    ⟨fun h => r ▸ h.image (continuous d),
     fun h => l ▸ h.image (continuous d)⟩⟩

theorem classification {z : W} {y : Space} (h : y∈cube (expand z)) :
    (¬IsConnected (after false z y) ↔ y=0 ∧ on z) ∧
    IsPathConnected (after true z y) := by
  rw [(same false z y).1,(same true z y).2]
  exact ⟨(classify true h).2.1,trivial h⟩

end
end KnotRoundTrip.Next.Spot.Ordered
