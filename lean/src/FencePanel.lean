import FencePrint

/-! All data are in one genuine P instance of bit length 126m+54.
Before deciding, a machine may inspect either half and all the
intervening rows repeatedly. On this family the occurrence of the
unique disconnected fiber is exactly equality of two m-bit rows. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section

open Complexity.SAT
open Spot.Free (board)
open Residue (decode)
abbrev Row (m : ℕ) := Fin m → Bool
def separator (m : ℕ) := List.replicate m false
def task {m : ℕ} (u v : Row m) := List.ofFn u++separator m++List.ofFn v
def panel {m : ℕ} (u v : Row m) := board (task u v)
def N (m : ℕ) := 126*m+54
variable {m i : ℕ} {u v : Row m}

theorem task_length (u v : Row m) : (task u v).length=3*m := by
  simp [task,separator];omega
theorem size (u v : Row m) : (panel u v).length=N m := by
  rw [panel,Residue.footprint,task_length,N];omega
theorem dimension (t : 0<m) (u v : Row m) : width (panel u v)=m := by
  rw [width,panel,Residue.key,task_length];omega

theorem lhs (u v : Row m) (t : i < m) : left (panel u v) i=u ⟨i,t⟩ := by
  have l : i < (List.ofFn u).length := by simpa
  rw [left,panel,Residue.key,task,List.append_assoc,Assignment.get_append_left _ _ _ l]
  simp [Assignment.get,t]
theorem rhs (u v : Row m) (t : i < m) : right (panel u v) i=v ⟨i,t⟩ := by
  have l : (List.ofFn u++separator m).length=2*m := by simp [separator];omega
  rw [right,dimension (by omega),panel,Residue.key,task,Assignment.get,List.getElem?_append_right
    (by rw [l];omega),l,Nat.add_sub_cancel_left]
  simp [t]

theorem compare (t : 0<m) (u v : Row m) : equality (panel u v) ↔ u=v := by
  rw [equality,same,dimension t]
  constructor
  · intro h
    funext i;exact (lhs u v i.isLt).symm.trans ((h i i.isLt).trans (rhs u v i.isLt))
  rintro rfl i h;rw [lhs _ _ h,rhs _ _ h]

theorem verdict (t : 0<m) (u v : Row m) : panel u v∈problem ↔ u=v := by
  rw [answer,compare t]
  exact and_iff_right (Flags.entry _)

theorem contour (t : 0<m) (u v : Row m) :
    let z := panel u v
    (∀ y, critical z y ↔ u=v ∧ y=0) ∧
    (u=v → chi (source z)=2-(-2:ℤ)^m) ∧
    (u≠v → chi (source z)=1) ∧
    (ContractibleSpace ↥(cube (print false z)) ↔ u≠v) ∧
    ContractibleSpace ↥(cube (print true z)) := by
  let z := panel u v
  have j := compare t u v
  have k := comparison (task u v) (show 0<width z from Nat.succ_pos _) (left z) (right z)
  refine ⟨fun y => by rw [localizes,verdict t],fun e => ?_,fun e => off_chi (mt j.mp e),?_,?_⟩
  · have b := same_chi (show same (width z) (left z) (right z) from j.mpr e)
    exact b.trans (by rw [dimension t])
  · rw [panel,raw]
    exact k.2.2.1.trans (not_congr j)
  rw [panel,raw];exact k.2.2.2.1

end
end KnotRoundTrip.Next.Fence
