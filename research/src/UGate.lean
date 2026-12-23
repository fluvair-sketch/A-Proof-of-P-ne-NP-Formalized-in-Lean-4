import Mathlib.Tactic.Group
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Group-colouring semantics, with the left strand over at a
positive crossing. Block actions are read from left to right in time.
The controls form a separate set; a block never uses its own target. -/
namespace KnotRoundTrip.Next.Universal
section Crossing
variable {G : Type} [Group G]
def conj (a b : G) := a*b*a⁻¹
theorem nest (a b c : G) : conj a (conj b c)=conj (a*b) c := by
  unfold conj;group
theorem undo (a b : G) : conj a⁻¹ (conj a b)=b := by unfold conj;group
theorem sd (a b c : G) : conj a (conj b c)=conj (conj a b) (conj a c) := by
  unfold conj;group
def over (a b : G) := (conj a b,a)
def under (a b : G) := (b,conj b⁻¹ a)
theorem inverse (a b : G) :
    under (over a b).1 (over a b).2=(a,b) ∧ over (under a b).1 (under a b).2=(a,b) := by
  simp only [under,over,Prod.mk.injEq,true_and,and_true,conj];constructor <;> group

abbrev Three (G : Type) := G × G × G
def one (x : Three G) : Three G := ((over x.1 x.2.1).1,(over x.1 x.2.1).2,x.2.2)
def two (x : Three G) : Three G := (x.1,over x.2.1 x.2.2)
def minus1 (x : Three G) : Three G := ((under x.1 x.2.1).1,(under x.1 x.2.1).2,x.2.2)
def minus2 (x : Three G) : Three G := (x.1,under x.2.1 x.2.2)
theorem YB (x : Three G) : one (two (one x))=two (one (two x)) := by
  simp only [one,two,over,Prod.mk.injEq,and_true]
  exact (sd _ _ _).symm

/-- Two opposite colours can travel over any intervening strand. -/
theorem route (a t : G) :
    one (two (t,t⁻¹,a))=(a,t,t⁻¹) ∧ minus2 (minus1 (a,t,t⁻¹))=(t,t⁻¹,a) := by
  simp only [one,two,minus1,minus2,over,under,Prod.mk.injEq,true_and,and_true,conj]
  constructor <;> group

/-- A pure block, the control a on the left, target pair on the right.
Only the pairs (a,t) and (a,t⁻¹) have nonzero linking, both +1.
The reverse block has both −1. -/
theorem loopL (a t : G) :
    one (two (two (one (a,t,t⁻¹))))=(a,conj a t,(conj a t)⁻¹) ∧
    minus1 (minus2 (minus2 (minus1 (a,t,t⁻¹))))=(a,conj a⁻¹ t,(conj a⁻¹ t)⁻¹) := by
  simp only [one,two,minus1,minus2,over,under,Prod.mk.injEq,true_and,conj]
  all_goals repeat' first | constructor | group

theorem loopR (a t : G) :
    two (one (one (two (t,t⁻¹,a))))=(conj a t,(conj a t)⁻¹,a) ∧
    minus2 (minus1 (minus1 (minus2 (t,t⁻¹,a))))=(conj a⁻¹ t,(conj a⁻¹ t)⁻¹,a) := by
  simp only [one,two,minus1,minus2,over,under,Prod.mk.injEq,true_and,conj]
  all_goals repeat' first | constructor | group

end Crossing

section Words
variable {I G : Type} [Group G]
abbrev Word (I : Type) := List (I × Bool)
def factor (f : I → G) (u : I × Bool) : G := if u.2 then f u.1 else (f u.1)⁻¹
def negate (x : I × Bool) := (x.1,!x.2)
def opposite (w : Word I) : Word I := w.reverse.map negate
/-- Rightmost letter is applied first. -/
def value (f : I → G) (w : Word I) := (w.map (factor f)).prod
def linking [DecidableEq I] (i : I) (w : Word I) : ℤ :=
  (w.map (fun u => if i=u.1 then if u.2 then (1:ℤ) else -1 else 0)).sum
def comm (u v : Word I) := u++v++opposite u++opposite v

theorem join (f : I → G) (u v : Word I) : value f (u++v)=value f u*value f v := by
  simp [value]
theorem reverse (f : I → G) (u : Word I) : value f (opposite u)=(value f u)⁻¹ := by
  induction u with
  | nil => simp [opposite,value]
  | cons l u ih =>
    rw [show opposite (l::u)=opposite u++[negate l] by simp [opposite],join,ih]
    rcases l with ⟨a,s⟩
    cases s <;> simp [value,factor,negate]

theorem weight [DecidableEq I] (i : I) (u v : Word I) :
    linking i (u++v)=linking i u+linking i v := by simp [linking]
theorem subtract [DecidableEq I] (i : I) (u : Word I) :
    linking i (opposite u)= -linking i u := by
  induction u with
  | nil => simp [opposite,linking]
  | cons l u ih =>
    rw [show opposite (l::u)=opposite u++[negate l] by simp [opposite],weight,ih]
    rcases l with ⟨a,s⟩
    cases s <;> by_cases h : i=a <;> simp [linking,negate,h]

theorem zero [DecidableEq I] (i : I) (u v : Word I) : linking i (comm u v)=0 := by
  simp only [comm,weight,subtract];omega
theorem action (f : I → G) (u v : Word I) : value f (comm u v)=
    value f u*value f v*(value f u)⁻¹*(value f v)⁻¹ := by simp only [comm,join,reverse]
end Words

abbrev S := Equiv.Perm (Fin 6)
def t (i j : Fin 6) : S := Equiv.swap i j
def ref (i : Fin 5) := t ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩
def bit (b : Bool) := if b then ref 2 else ref 0
theorem distinct : bit false ≠ bit true := by
  intro eq
  have d : (0:Fin 6)=(1:Fin 6) := congrArg (fun a : S => a 0) eq.symm
  contradiction
theorem injective : Function.Injective bit := by
  rintro (_|_) (_|_) e <;> first | rfl | exact (distinct e).elim | exact (distinct e.symm).elim

section Encode
variable {I : Type}
abbrev Name (I : Type) := Fin 5 ⊕ I
def key (j : Fin 5) : Name I × Bool := (.inl j,true)
def colors (s : I → Bool) : Name I → S := Sum.elim ref (bit ∘ s)
def a (x : I) : Word (Name I) := [key 0,(.inr x,true)]
def g : Word (Name I) := [key 1,key 3,key 2,key 4,key 3]
def b (y : I) := g ++ a y ++ opposite g
def toffoli (x y : I) := comm (a x) (b y)
theorem charge [DecidableEq I] (x y : I) (k : Name I) : linking k (toffoli x y)=0 :=
  zero _ _ _
theorem size (x y : I) : (toffoli x y).length=28 := rfl

def relabel : S := ref 1 * ref 3 * ref 2 * ref 4 * ref 3
def A (x : Bool) := ref 0*bit x
def D (y : Bool) := conj relabel (A y)
def H (x y : Bool) := A x*D y*(A x)⁻¹*(D y)⁻¹

theorem simple (s : I → Bool) (x y : I) :
    value (colors s) (toffoli x y)=H (s x) (s y) := by
  have qa (z : I) : value (colors s) (a z)=A (s z) := by simp [value,factor,colors,a,key,A]
  have qg : value (colors s) g=relabel := by
    simp [value,factor,colors,g,key,relabel,mul_assoc]
  rw [toffoli,action,b,join,join,reverse,qg,qa,qa]
  rfl

set_option maxRecDepth 16384 in
theorem switch (x y z : Bool) : conj (H x y) (bit z)=bit (z ^^ (x && y)) := by
  have verified : ∀ x y z, ∀ i : Fin 6, conj (H x y) (bit z) i=bit (z ^^ (x && y)) i := by
    decide +kernel
  exact Equiv.ext (verified x y z)

theorem execute (s : I → Bool) (x y : I) (z : Bool) :
    conj (value (colors s) (toffoli x y)) (bit z)=bit (z ^^ (s x && s y)) := by
  rw [simple,switch]

end Encode
end KnotRoundTrip.Next.Universal
