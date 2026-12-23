import Weave.SharedFaces

/-!
Write a four-bit input as `(w,z)`, with two bits in each block. For each
nonzero `w`, a cube consists of the common row `(00,z)` and the row `(w,z)`.
-/
namespace Weave.AffineWall

open Weave.SharedFaces

abbrev Bits := Bool × Bool
abbrev Input := Bits × Bits
abbrev Transform := Input → V

def p00 : Bits := (false, false)
def p01 : Bits := (false, true)
def p10 : Bits := (true, false)
def p11 : Bits := (true, true)

def addBits (x y : Bits) : Bits := (Bool.xor x.1 y.1, Bool.xor x.2 y.2)

def add (x y : Input) : Input := (addBits x.1 y.1, addBits x.2 y.2)

/-- Preservation of all parallelograms over F₂, allowing a constant offset. -/
def IsAffine (T : Transform) : Prop :=
  ∀ x y z : Input, T (add x (add y z)) = vxor (T x) (vxor (T y) (T z))

def S (T : Transform) : V :=
  sum4 (T (p00,p00)) (T (p00,p01)) (T (p00,p10)) (T (p00,p11))

def R (T : Transform) : V :=
  sum4 (T (p00,p00)) (T (p01,p00)) (T (p10,p00)) (T (p11,p00))

private theorem self_xor (x : V) : vxor x x = zero := by
  have h (b : Bool) : Bool.xor b b = false := by cases b <;> rfl
  exact Prod.ext (h x.1) (Prod.ext (h x.2.1) (h x.2.2))

theorem face_zero {T : Transform} (ha : IsAffine T) {a b c d : Input}
    (h : add b (add c d) = a) : sum4 (T a) (T b) (T c) (T d) = zero := by
  rw [sum4, ← ha b c d, h]
  exact self_xor _

theorem affine_faces_zero {T : Transform} (ha : IsAffine T) :
    (S T, R T) = (zero, zero) := by
  have hs : S T = zero := face_zero ha (a := (p00,p00)) (b := (p00,p01))
    (c := (p00,p10)) (d := (p00,p11)) rfl
  have hr : R T = zero := face_zero ha (a := (p00,p00)) (b := (p01,p00))
    (c := (p10,p00)) (d := (p11,p00)) rfl
  exact Prod.ext hs hr

/-- Only the first image of the second row has been specified. -/
def CanComplete (a b c d e : V) : Prop :=
  ∃ i j k : V, List.Perm [a,b,c,d,e,i,j,k] all8

/-- The three completions may be chosen independently. -/
theorem seven_images {a b c d e f g : V} (he : CanComplete a b c d e)
    (hf : CanComplete a b c d f) (hg : CanComplete a b c d g) :
    (sum4 a b c d, sum4 a e f g) ≠ (zero, zero) := by
  obtain ⟨_, _, _, pe⟩ := he
  obtain ⟨_, _, _, pf⟩ := hf
  obtain ⟨_, _, _, pg⟩ := hg
  exact SharedFaces.three_cubes pe pf pg

def cube (T : Transform) (w : Bits) : List V :=
  [T (p00,p00), T (p00,p01), T (p00,p10), T (p00,p11),
   T (w,p00),   T (w,p01),   T (w,p10),   T (w,p11)]

def Passes (T : Transform) (w : Bits) : Prop := (cube T w).Perm all8

def Three (T : Transform) : Prop := Passes T p01 ∧ Passes T p10 ∧ Passes T p11

theorem completes_of_pass {T : Transform} {w : Bits} (h : Passes T w) :
    CanComplete (T (p00,p00)) (T (p00,p01)) (T (p00,p10)) (T (p00,p11)) (T (w,p00)) :=
  ⟨T (w,p01), T (w,p10), T (w,p11), h⟩

theorem three_forces {T : Transform} (h : Three T) : (S T, R T) ≠ (zero, zero) :=
  seven_images (completes_of_pass h.1) (completes_of_pass h.2.1) (completes_of_pass h.2.2)

theorem no_affine_three {T : Transform} (h : Three T) : ¬ IsAffine T :=
  fun ha => three_forces h (affine_faces_zero ha)

/-- Retain the two `z` bits and compute only the first output bit. -/
def keepZ (f : Bits → Bool) : Transform := fun x => (f x.1, x.2)

def orMap : Transform := keepZ (fun w => w.1 || w.2)

/-- Each output list is definitionally `all8`, in its given order. -/
theorem or_three : Three orMap :=
  ⟨List.Perm.refl all8, List.Perm.refl all8, List.Perm.refl all8⟩

theorem or_not_affine : ¬ IsAffine orMap := no_affine_three or_three

private theorem keepZ_affine (f : Bits → Bool)
    (hf : ∀ u v, f (addBits u v) = Bool.xor (f u) (f v)) : IsAffine (keepZ f) := by
  intro x y z
  apply Prod.ext
  · change f (addBits x.1 (addBits y.1 z.1)) = Bool.xor (f x.1) (Bool.xor (f y.1) (f z.1))
    rw [hf, hf]
  · rfl

private def parityBit (w : Bits) : Bool := Bool.xor w.1 w.2

private theorem parityBit_add (u v : Bits) :
    parityBit (addBits u v) = Bool.xor (parityBit u) (parityBit v) := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def AffinePair (u v : Bits) : Prop :=
  ∃ T : Transform, IsAffine T ∧ Passes T u ∧ Passes T v

/-- Each pair works: use respectively `w₁ XOR w₂`, `w₂`, or `w₁`. -/
theorem affine_pairs : AffinePair p01 p10 ∧ AffinePair p01 p11 ∧ AffinePair p10 p11 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨keepZ parityBit, keepZ_affine parityBit parityBit_add,
      List.Perm.refl all8, List.Perm.refl all8⟩
  · exact ⟨keepZ Prod.snd, keepZ_affine Prod.snd (fun _ _ => rfl),
      List.Perm.refl all8, List.Perm.refl all8⟩
  · exact ⟨keepZ Prod.fst, keepZ_affine Prod.fst (fun _ _ => rfl),
      List.Perm.refl all8, List.Perm.refl all8⟩

end Weave.AffineWall
