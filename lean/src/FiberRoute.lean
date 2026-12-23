import FiberCompiler
import FiberBalance

/-! Two compressions and one identification. The intermediate spaces may
be entirely different. The only datum being checked at a port is a Boolean
mark attached to the object travelling there. We do not assume that either
compression is computable, faithful, or even one-to-one. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Stars (W)
open scoped Classical
noncomputable section

structure Route (X Y Z : Type) where
  down : X → Y
  up : Y → Z
  glue : Z → X

namespace Route
variable {X Y Z : Type} (r : Route X Y Z)
def lap (x : X) := r.glue (r.up (r.down x))

structure Check (X Y Z : Type) where
  start : X → Bool
  middle : Y → Bool
  finish : Z → Bool

variable (q : Check X Y Z)
def d1 (x : X) := q.start x ^^ q.middle (r.down x)
def d2 (x : X) := q.middle (r.down x) ^^ q.finish (r.up (r.down x))
def joint (x : X) := q.finish (r.up (r.down x)) ^^ q.start (r.lap x)
def body (x : X) := r.d1 q x ^^ r.d2 q x
def net (x : X) := r.joint q x ^^ r.body q x

theorem telescope (x : X) : r.net q x = (q.start x ^^ q.start (r.lap x)) := by
  exact (by decide : ∀ a b c d : Bool,
    ((c ^^ d) ^^ ((a ^^ b) ^^ (b ^^ c))) = (a ^^ d))
    (q.start x) (q.middle (r.down x)) (q.finish (r.up (r.down x))) (q.start (r.lap x))

theorem fork {x : X} (h : r.net q x = true) :
    (r.joint q x = true ∧ r.body q x = false) ∨
    (r.joint q x = false ∧ r.body q x = true) :=
  (by decide : ∀ a b : Bool, (a ^^ b) = true →
    (a=true ∧ b=false) ∨ (a=false ∧ b=true)) _ _ h

theorem tight {x : X} (h : r.net q x = true) (sealed : r.joint q x=false) :
    (r.d1 q x=true ∧ r.d2 q x=false) ∨ (r.d1 q x=false ∧ r.d2 q x=true) := by
  rw [net,sealed,Bool.false_xor,body] at h
  exact (by decide : ∀ a b : Bool, (a ^^ b) = true →
    (a=true ∧ b=false) ∨ (a=false ∧ b=true)) _ _ h

theorem intact {x : X} (h : r.net q x = true) (a : r.d1 q x=false) (b : r.d2 q x=false) :
    r.joint q x = true := by simpa only [net,body,a,b,Bool.false_xor,Bool.xor_false] using h

/-- Under a coherent relabeling, the actual mismatch does not move.
A new label on a chart also changes both adjacent transport maps. -/
theorem rechart {X' Y' Z' : Type} (u : X ≃ X') (v : Y ≃ Y') (w : Z ≃ Z')
    (x : X) :
    let r' : Route X' Y' Z' := ⟨v ∘ r.down ∘ u.symm, w ∘ r.up ∘ v.symm,
      u ∘ r.glue ∘ w.symm⟩
    let q' : Check X' Y' Z' := ⟨q.start ∘ u.symm, q.middle ∘ v.symm, q.finish ∘ w.symm⟩
    r'.d1 q' (u x) = r.d1 q x ∧ r'.d2 q' (u x) = r.d2 q x ∧
      r'.joint q' (u x) = r.joint q x := by
  simp only [d1,d2,joint,lap,Function.comp_apply,Equiv.symm_apply_apply,and_self]

/-- The two interior steps are completely intact across all inputs.
Then two inputs with different marks cannot be collapsed to one middle
state or one final state. -/
theorem necessary_separation (a b : X) (diff : q.start a ≠ q.start b)
    (one : ∀ x, r.d1 q x=false) (two : ∀ x, r.d2 q x=false) :
    r.down a ≠ r.down b ∧ r.up (r.down a) ≠ r.up (r.down b) := by
  have eq (x : X) : q.start x = q.finish (r.up (r.down x)) := by
    exact (by decide : ∀ u v w : Bool,
      (u ^^ v) = false → (v ^^ w) = false → u=w) _ _ _ (one x) (two x)
  have last : r.up (r.down a) ≠ r.up (r.down b) := fun h =>
    diff ((eq a).trans ((congrArg q.finish h).trans (eq b).symm))
  exact ⟨fun h => last (congrArg r.up h),last⟩
end Route

def marked (y a : W) := decide (Shores.hole y a)

def Once (R : W → W) (y : W) := ∃ a, marked y a ≠ marked y (R a)

theorem exact_support {x y h : W} (build : Built x y) (one : Shores.hole y h)
    {Y Z : Type} (r : Route W Y Z) (u : Y → Bool) (v : Z → Bool) (a : W) :
    r.net ⟨marked y,u,v⟩ a = true ↔
      (a=h ∧ r.lap a ≠ h) ∨ (a≠h ∧ r.lap a=h) := by
  rw [Route.telescope]
  change (marked y a ^^ marked y (r.lap a)) = true ↔ _
  have left (w : W) : marked y w = decide (w=h) := decide_eq_decide.mpr (singleton build one w)
  rw [left,left]
  generalize r.lap a = b
  by_cases h1 : a=h <;> by_cases h2 : b=h <;> simp [h2,h1]

theorem active_iff {x y h : W} (build : Built x y) (one : Shores.hole y h)
    {Y Z : Type} (r : Route W Y Z) (u : Y → Bool) (v : Z → Bool) :
    r.net ⟨marked y,u,v⟩ h = true ↔ r.lap h ≠ h := by
  rw [exact_support build one]
  simp

/-- Unique exception + permutation = either no discrepancy or exactly
two oriented endpoints. Location of the exception is not inferred. -/
theorem permutation {x y h : W} (build : Built x y) (one : Shores.hole y h)
    {Y Z : Type} (r : Route W Y Z) (u : Y → Bool) (v : Z → Bool)
    (e : W ≃ W) (lap : ∀ a, r.lap a=e a) (move : e h≠h) (a : W) :
    r.net ⟨marked y,u,v⟩ a = true ↔ a=h ∨ a=e.symm h := by
  rw [exact_support build one,lap,← Equiv.eq_symm_apply]
  by_cases first : a=h
  · subst a;simp [move]
  · simp [first]

theorem odd_support {x y h : W} (build : Built x y) (one : Shores.hole y h)
    {Y Z : Type} (r : Route W Y Z) (u : Y → Bool) (v : Z → Bool)
    (twist : ∀ a, r.lap a = flip a) (a : W) :
    r.net ⟨marked y,u,v⟩ a = true ↔ a=h ∨ a=flip h := by
  let e : W ≃ W := ⟨flip,flip,twice,twice⟩
  exact permutation build one r u v e twist (free (pos build one)) a

/-- A single ticket shared by h and its flip loses the mark before
regluing. This is an obstruction to factoring through this particular
middle record, even for an arbitrary mathematical decoder. -/
theorem merged_breaks {x y h : W} (build : Built x y) (one : Shores.hole y h)
    {Y Z : Type} (r : Route W Y Z) (u : Y → Bool) (v : Z → Bool)
    (merge : r.down h = r.down (flip h)) :
    let q : Route.Check W Y Z := ⟨marked y,u,v⟩
    r.d1 q h = true ∨ r.d1 q (flip h) = true := by
  have b : marked y h = true := decide_eq_true one
  have c : marked y (flip h) = false := decide_eq_false (fun miss =>
    miss.2 (partner build one).2)
  dsimp only [Route.d1]
  rw [b,c,merge]
  cases u (r.down (flip h)) <;> decide

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.Route.telescope
#print axioms BarrierRoundTrip.Thread.Route.rechart
#print axioms BarrierRoundTrip.Thread.active_iff
#print axioms BarrierRoundTrip.Thread.permutation
#print axioms BarrierRoundTrip.Thread.odd_support
#print axioms BarrierRoundTrip.Thread.merged_breaks
