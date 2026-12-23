import SeamSpace
import SeamShape

/-! Reconstruct a point from the two actual control coordinates,
the graph fields and the required base assignment. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

variable {a : Data} {b : Bool}

def stamp (G : Graph) (z : W) (p : Space) (v : ℝ×ℝ) :=
  Function.update (Function.update p (post G z) v.1) (endAt G z) v.2
def assemble (G : Graph) (z : W) (y : Space) (a : Data) :=
  stamp G z (insertAt G true z y a.1) a.2

theorem place_1 (G : Graph) (z : W) (p : Space) (v : ℝ×ℝ) :
    stamp G z p v (post G z)=v.1 := by simp [stamp,endAt]
theorem place_2 (G : Graph) (z : W) (p : Space) (v : ℝ×ℝ) :
    stamp G z p v (endAt G z)=v.2 := Function.update_self _ _ _
theorem before {v : ℝ×ℝ} (t : i<post G z) : stamp G z p v i=p i := by
  rw [stamp,Function.update_of_ne (by unfold endAt;omega : i≠endAt G z),
    Function.update_of_ne t.ne]
theorem stamp_c {T : Type*} [TopologicalSpace T] {p : T → Space} {a : T → ℝ×ℝ}
    (G : Graph) (z : W) (s : Continuous p) (t : Continuous a) :
    Continuous (fun x => stamp G z (p x) (a x)) := by
  apply continuous_pi
  intro i
  by_cases h : i=endAt G z
  · subst i;simp only [place_2];exact continuous_snd.comp t
  by_cases v : i=post G z
  · subst i;simp only [place_1];exact continuous_fst.comp t
  simp only [stamp,Function.update_of_ne v,Function.update_of_ne h]
  exact (continuous_apply _).comp s

theorem assemble_c (G : Graph) (z : W) (y : Space) :
    Continuous (assemble G z y) :=
  stamp_c _ _ (Flags.c_insert _ _ _ continuous_fst continuous_const) continuous_snd

theorem base_eq (t : y∈cube (Elevator.Middle.expand z)) (G : Graph) (a : Data) :
    proj z (assemble G z y a)=y := by
  have u := Flags.preserve G true t a.1
  refine Eq.trans ?_ u
  funext i
  rw [proj,proj];split
  · have m := (far G z).2
    apply before
    unfold Spot.spare at m;omega
  rfl

theorem stored (h : a.1∈model G) (z : W) (y : Space) :
    readout G z (assemble G z y a)=a := by
  have k : Flags.read G z (assemble G z y a)=Flags.read G z (insertAt G true z y a.1) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change Flags.values _ _ _ _=Flags.values _ _ _ _
      rw [Flags.values,Flags.values]
      split
      · rename_i l
        rw [assemble,before (below z l)]
      rfl
    change Flags.slackAt _ _ _ _=Flags.slackAt _ _ _ _
    rw [Flags.slackAt,Flags.slackAt]
    split
    · rename_i l
      exact before (lowWire _ l.le)
    rfl
  rw [readout,k,Flags.scanned h,assemble,place_1,place_2]

theorem stamps (v : valid G d y a) (m : y∈cube (Elevator.Middle.expand z)) :
    Chambers.Geo.unit (assemble G z y a) ∧ support G d z (assemble G z y a) ∧
    Flags.allowed G z (assemble G z y a) := by
  have t := Flags.valid v.1 m true
  have h := stored v.1 z y
  refine ⟨fun i => ?_,fun i q => ?_,?_,?_⟩
  · by_cases e : i=post G z
    · subst i;rw [assemble,place_1];exact v.2.1
    by_cases f : i=endAt G z
    · subst i;rw [assemble,place_2];exact v.2.2.1
    rw [assemble,stamp,Function.update_of_ne f,Function.update_of_ne e];exact t.1 i
  · have u := room G d z
    have r : width (Flags.formula G true z)≤width (formula G d z) := by
      rw [width,width,formula,CNF.encode_append,List.length_append];omega
    rw [assemble,stamp,Function.update_of_ne (by omega : i≠endAt G z),
      Function.update_of_ne (by unfold endAt at u;omega : i≠post G z)]
    exact t.2.1 _ (r.trans q)
  · rw [assemble,before (lowWire z le_rfl)];exact t.2.2.1
  rw [show Flags.read G z (assemble G z y a)=a.1 from congrArg Prod.fst h]
  exact v.1

end
end KnotRoundTrip.Next.Seam
