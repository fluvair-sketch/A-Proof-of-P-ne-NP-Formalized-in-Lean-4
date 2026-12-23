import FlagUnique
import ResiduePanel

/-! The variable graph is encoded in public task bits. It is not an
index selected after seeing a witness. The declaration uses only the
ordinary FP readback of these bits; no oracle is used here. -/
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

open Residue (decode)
open scoped ContinuousMap

def dimension (z : W) := (pairFst (decode z)).length+1
def forbid (z : W) (i j : ℕ) := decide (i≠j) &&
  Assignment.get (pairSnd (decode z)) (i*dimension z+j)
def graph (z : W) : Graph :=
  ⟨dimension z,Nat.succ_pos _,forbid z,fun i => by simp [forbid]⟩

def table (G : Graph) := (List.range (G.size*G.size)).map fun k =>
  G.exclude (k/G.size) (k%G.size)
def record (G : Graph) : W :=
  pair (List.replicate (G.size-1) false) (table G++List.replicate 8 false)
def publicBoard (G : Graph) := board (record G)

theorem enough_slots (G : Graph) : 8≤(record G).length := by simp [record];omega
theorem scale (G : Graph) : (graph (publicBoard G)).size=G.size := by
  simp only [graph,publicBoard,dimension,Residue.key,record,pairFst_pair,List.length_replicate]
  have := G.pos;omega

theorem codebook (a : i<G.size) (b : j<G.size) :
    (graph (publicBoard G)).exclude i j=G.exclude i j := by
  by_cases e : i=j
  · subst j;rw [Graph.loop,Graph.loop]
  have s : dimension (publicBoard G)=G.size := scale _
  have v : i*G.size+j<G.size*G.size := by
    have u := Nat.mul_le_mul_right G.size (show i+1≤G.size from a)
    rw [Nat.succ_mul] at u
    omega
  change forbid _ _ _=_
  rw [forbid,s,decide_eq_true e,Bool.true_and,publicBoard,Residue.key,record,pairSnd_pair]
  rw [Assignment.get_append_left _ _ _ (by simpa [table] using v)]
  have d : (i*G.size+j)/G.size=i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ G.pos,Nat.div_eq_of_lt b,Nat.zero_add]
  have m : (i*G.size+j)%G.size=j := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]
  simp [Assignment.get,table,v,d,m]

theorem known (G : Graph) : simplex (graph (publicBoard G))=simplex G := by
  let H := graph (publicBoard G)
  have eq : H.size=G.size := scale _
  have t (x : Space) : compatible H x ↔ compatible G x := by
    rw [compatible,compatible,eq]
    exact ⟨fun s i u j v m => s i u j v ((codebook u v).trans m),
      fun s i u j v m => s i u j v ((codebook u v).symm.trans m)⟩
  change simplex H=simplex G
  ext x
  simp only [simplex,Set.mem_ofPred_eq,face,t,fits,mass,eq]

theorem universal (G : Graph) (d : Bool) :
    Nonempty (↥(top (graph (publicBoard G)) d (publicBoard G)) ≃ₕ ↥(simplex G)) := by
  have h := realization (graph (publicBoard G)) d (record G)
  rw [←known G]
  exact ⟨h⟩

end
end KnotRoundTrip.Next.Flags
