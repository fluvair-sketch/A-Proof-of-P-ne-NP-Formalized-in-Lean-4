import LeafSize
import LeafDifference

/-! Exactly the same literal ticket, position for position, before
the decision changes. Even an independent copy of that ticket cannot
tell these two pressed boards apart. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

open Expand (piece links)
open Shores (payload span)
theorem natural (u v : W) (d : Bool) : canonical (exhibit u v d) := valid _ _
theorem sameN (u v : W) (d : Bool) : N (exhibit u v d)=N (exhibit u v false) :=
  (count_at _ _).trans (count_at _ _).symm
theorem sameB (u v : W) (d : Bool) :
    Overall.best (exhibit u v d) = Overall.best (exhibit u v false) := by
  funext i;rw [Overall.best,Overall.best,exhibit,exhibit,(columns _ _).2,(columns _ _).2]
theorem same_links (e : N x=N y) (h : Overall.best x = Overall.best y) : links x=links y := by
  have t : Expand.link x=Expand.link y := by funext i;simp only [Expand.link,e,h]
  rw [links,links,e,t]
theorem code_size (d : Bool) (z : W) :
    (emit d z).length=(hull z).length+ (shifted (piece d z) (N z)+(links z).encode.length) := by
  rw [emit,Expand.form,CNF.encode_append,CNF.encode_append,List.length_append,List.length_append];rfl

theorem unchanged (u v : W) (d i : Bool) :
    (emit i (exhibit u v d)).length=(emit i (exhibit u v false)).length := by
  have a := sameN u v d
  rw [code_size,code_size,root_size a,same_links a (sameB _ _ _),a,
    piece,piece,sum,sum,sum,sum,local_size u v _ d]
theorem top_fixed (u v : W) (d : Bool) :
    top (exhibit u v d)=top (exhibit u v false) := by
  funext i
  simp only [top,Expand.join,sameN u v d,sameB u v d]
theorem same_ticket (u v : W) (d : Bool) :
    ticket (exhibit u v d)=ticket (exhibit u v false) := by
  have e : L (exhibit u v d)=L (exhibit u v false) := congrArg (·+1) (unchanged u v d false)
  rw [ticket,ticket,e,top_fixed u v d]
def shared (u v : W) := anchor (exhibit u v false)

theorem same_address (u v : W) (d : Bool) : anchor (exhibit u v d)=shared u v := by
  have h (j) : clean (exhibit u v j) := (natural _ _ _).2.2.1
  rw [shared,anchor,anchor,ite_eq_left (h d),ite_eq_left (h false),
    key,key,span,span,unchanged u v d false,same_ticket u v d]

theorem votes (u v : W) (d i : Bool) :
    ThreeSAT.Witness (emit i (exhibit u v d)) (payload (shared u v)) ∧
    candidate (emit i (exhibit u v d)) (shared u v) ∧
    (Thread.best (emit i (exhibit u v d)) (shared u v) ↔
      ¬(i=true ∧ u∈SAT.language ∧ (d=true ∨ v∈SAT.language))) := by
  let z := exhibit u v d
  have h : clean z := (natural _ _ _).2.2.1
  have p : trigger z ↔ u∈SAT.language ∧ (d=true ∨ v∈SAT.language) :=
    (intrinsic ((canonical_iff _).mp (natural _ _ _)).1).symm.trans (meanings _ _ _)
  rw [←same_address u v d]
  refine ⟨?_,valid_both _ _,(at_anchor _ _).trans (not_congr (and_congr_right fun _ => p))⟩
  rw [anchor,ite_eq_left h];exact (fixed h i).2

theorem same_query (u v : W) (d : Bool) :
    (raw (stem u v) d).length=(raw (stem u v) false).length ∧
    compress (raw (stem u v) d)=exhibit u v d ∧
    (∀ i, compress (emit i (exhibit u v d))=exhibit u v d) ∧
    (∀ i, ThreeSAT.Witness (emit i (exhibit u v d)) (payload (shared u v))) := by
  have e : exhibit u v d=compress (raw (stem u v) d) := (pressed _ _).2.symm
  exact ⟨root_size (sameN _ _ _),e.symm,fun i => by rw [e,Expand.fixed_point],fun _ => (votes _ _ _ _).1⟩
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
