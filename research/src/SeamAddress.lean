import SeamWitness

/-! Re-encode all positive addresses. The suffix beginning with
the first delimiter is copied verbatim. The zero fallback and
all other addresses beginning with zero are left in place. -/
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

open Shores (side payload span)
open Spot (tailBits)
open Thread (candidate)

def body (G : Graph) (z r : W) :=
  doubleBits (rewriteWord G z (pairFst r))++tailBits r
def perm (G : Graph) (z a : W) := if side a then true::body G z (a.drop 1) else a

theorem read_body (G : Graph) (z t : W) :
    pairFst (body G z t)=rewriteWord G z (pairFst t) ∧
    tailBits (body G z t)=tailBits t ∧
    (body G z t).length=t.length ∧ body G z (body G z t)=t := by
  have h : pairFst (body G z t)=rewriteWord G z (pairFst t) := by
    rw [body,Spot.read_all,(Spot.factor t).2,List.append_nil]
  have l : tailBits (body G z t)=tailBits t := by
    rw [tailBits,h,body,←doubleBits_length,List.drop_left]
  refine ⟨h,l,?_,?_⟩
  · have u := congrArg List.length (Spot.factor t).1
    rw [List.length_append,doubleBits_length] at u
    rw [body,List.length_append,doubleBits_length,length];exact u
  rw [body,h,l,reverse,(Spot.factor t).1]

theorem undo (G : Graph) (z : W) : Function.Involutive (perm G z) := by
  rintro (_|⟨(_|_),a⟩)
  · rfl
  · rfl
  change true::body G z (body G z a)=true::a
  rw [(read_body _ _ _).2.2.2]

theorem head (G : Graph) (z a : W) : side (perm G z a)=side a := by
  rw [perm];split
  · rename_i h;exact h.symm
  rfl
theorem same_size (G : Graph) (z a : W) : (perm G z a).length=a.length := by
  rcases a with _|⟨(_|_),a⟩
  · rfl
  · rfl
  exact congrArg Nat.succ (read_body G z a).2.2.1

theorem addresses (G : Graph) (z : W) {a : W} (p : side a=true) :
    payload (perm G z a)=rewriteWord G z (payload a) := by
  rw [perm,ite_eq_left p]
  exact (read_body _ _ _).1
theorem untouched (G : Graph) (z : W) {a : W} (p : Spot.wire (payload a)=true) :
    perm G z a=a := by
  rcases a with _|⟨(_|_),a⟩
  · rfl
  · rfl
  change true::body G z a=true::a
  change Spot.wire (pairFst a)=true at p
  rw [body,rewriteWord,ite_eq_left p,(Spot.factor a).1]

theorem corridor {a : W} (u : side a=true) :
    candidate (text G d z) a ↔ a.length=span (text G d z) ∧ proofAt G d z (payload a) := by
  have n : a≠Shores.repeated (text G d z) false := by
    intro e;rw [e,Shores.repeated_side] at u;contradiction
  rw [candidate,or_iff_right n,and_iff_right u];rfl

theorem transports (G : Graph) (d : Bool) (z a : W) :
    candidate (text G d z) a ↔ candidate (text G (!d) z) (perm G z a) := by
  have l : span (text G d z)=span (text G (!d) z) := by simp only [span,identical]
  by_cases u : side a=true
  · rw [corridor u,corridor ((head _ _ _).trans u),same_size,l,addresses G z u,bijective G d]
  rw [perm,ite_eq_right u,candidate,candidate,Shores.repeated,Shores.repeated,l]
  simp [u]

theorem at_probe (G : Graph) (d : Bool) (z a : W) :
    let X := text G d z
    let Y := text G (!d) z
    Positive.witness X (Positive.Lap.probe X) a ↔
    Positive.witness Y (Positive.Lap.probe Y) (perm G z a) := by
  dsimp only
  rw [Spot.at_probe,Spot.at_probe,same_size,head]
  by_cases h : side a=true
  · have t := transports G d z a
    rw [corridor h,corridor ((head _ _ _).trans h),same_size] at t
    rw [and_iff_right h,and_iff_right h]
    exact t
  simp [h]

end
end KnotRoundTrip.Next.Seam
