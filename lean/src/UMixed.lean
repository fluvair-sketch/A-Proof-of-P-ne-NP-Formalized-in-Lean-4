import U38
import USelect

/-! Unknown types on the first m components. The frame proof is
strengthened to labels that may have trivial flux. -/
namespace KnotRoundTrip.Next.Universal.Small
open Frame (Ref Valid joins flat Active)
open Palette (Edge)
abbrev Tuple (I : Type) := Name I → Shade
variable {I : Type}

def data (f : Tuple I) : Frame.Label I := fun j => flux (f j)
def base (idx : I → Fin 5) : Tuple I :=
  fun j => .inl ⟨Frame.base idx j,by
    cases j with
    | inl i => exact Frame.reference.tag i
    | inr i => exact Frame.reference.tag (idx i)⟩
def shifted (idx : I → Fin 5) (p : S) : Tuple I := fun i => move p (base idx i)
theorem values (idx : I → Fin 5) (p : S) : data (shifted idx p)=Frame.orbit idx p :=
  funext fun i => tracks p (base idx i)
theorem simple (idx : I → Fin 5) : Function.Injective (shifted idx) := by
  intro p q e
  apply Frame.separate idx
  rw [←values,←values,e]
theorem recovery (idx : I → Fin 5) (p : S) (x : Tuple I)
    (e : data x=Frame.orbit idx p) : x=shifted idx p := by
  rw [←values] at e
  funext j
  have v := congrFun e j
  simp only [data,shifted,base] at v ⊢
  exact code (a:=twist p ⟨Frame.base idx j,by
    cases j with
    | inl i => exact Frame.reference.tag i
    | inr i => exact Frame.reference.tag (idx i)⟩) v

def Quiet (x : Tuple I) := flat (data x)

abbrev Test (I : Type) := Fin 12 ⊕ (I × Name I)

def instruction (r : Ref) : Fin 12 → S × S
  | 0 => (r 0,r 2) | 1 => (r 0,r 3) | 2 => (r 0,r 4)
  | 3 => (r 1,r 3) | 4 => (r 1,r 4) | 5 => (r 2,r 4)
  | 6 => (r 0,(r 1*r 2)^3) | 7 => (r 2,(r 1*r 0)^3)
  | 8 => (r 1,(r 2*r 3)^3) | 9 => (r 3,(r 2*r 1)^3)
  | 10 => (r 2,(r 3*r 4)^3) | 11 => (r 4,(r 3*r 2)^3)
def probe (idx : I → Fin 5) (x : Tuple I) : Test I → S × S
  | .inl i => instruction (fun j => data x (.inl j)) i
  | .inr (i,j) => (data x (.inr i)*data x (.inl (idx i)),data x j)

def Checks (idx : I → Fin 5) (x : Tuple I) :=
  ∀ j, joins (probe idx x j).1 (probe idx x j).2

theorem fromValid {r : Ref} (h : Valid r) (i : Fin 12) :
    joins (instruction r i).1 (instruction r i).2 := by
  fin_cases i
  · exact h.f02
  · exact h.f03
  · exact h.f04
  · exact h.f13
  · exact h.f14
  · exact h.f24
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d
  · exact h.e
  · exact h.f

theorem shifted_pass (idx : I → Fin 5) (p : S) : Checks idx (shifted idx p) := by
  obtain ⟨t,_,h⟩ := Frame.included idx p
  rintro (i|⟨i,j⟩)
  · simp only [probe,values]
    exact fromValid t _
  simp only [probe,values];exact h i j

theorem quiet_pass (idx : I → Fin 5) (x : Tuple I) (q : Quiet x) : Checks idx x := by
  have tri (i j k : Name I) : joins (data x i) ((data x j*data x k)^3) := by
    have e := Frame.prod (q j i) (q k i)
    rw [pow_succ,pow_two]
    exact Frame.symm (Frame.prod (Frame.prod e e) e)
  rintro (i|⟨i,j⟩)
  · fin_cases i <;> simp only [probe,instruction] <;> first | apply q | apply tri
  exact Frame.prod (q _ _) (q _ _)

theorem connect {a b c : Shade} (far : joins (flux a) (flux c))
    (test : joins (flux a) ((flux b*flux c)^3)) (h : joins (flux b) (flux c)) :
    joins (flux a) (flux b) := by
  have two : (flux b*flux c)^2=1 := by
    rw [pow_two,mul_assoc,← mul_assoc (flux c) (flux b) (flux c),
      show flux c*flux b=flux b*flux c from Frame.symm h,mul_assoc (flux b) (flux c) (flux c),
      square,mul_one,square]
  rw [show 3=2+1 from rfl,pow_succ,two,one_mul] at test
  exact Frame.symm (Frame.cancel (Frame.symm test) (Frame.symm far))

theorem awake {a b : Shade} (h : ¬joins (flux a) (flux b)) : Active (flux a) := by
  cases a with
  | inl u => exact u.property
  | inr u => exact (h (by change joins 1 _;simp [joins])).elim

theorem mixed {idx : I → Fin 5} {x : Tuple I} (h : Checks idx x) :
    Quiet x ∨ ∃ p : S, x=shifted idx p := by
  let r := fun i => flux (x (.inl i))
  have a : joins (r 0) (r 2) := h (.inl 0)
  have b : joins (r 0) (r 3) := h (.inl 1)
  have c : joins (r 0) (r 4) := h (.inl 2)
  have d : joins (r 1) (r 3) := h (.inl 3)
  have e : joins (r 1) (r 4) := h (.inl 4)
  have f : joins (r 2) (r 4) := h (.inl 5)
  have g : joins (r 0) ((r 1*r 2)^3) := h (.inl 6)
  have j : joins (r 2) ((r 1*r 0)^3) := h (.inl 7)
  have k : joins (r 1) ((r 2*r 3)^3) := h (.inl 8)
  have l : joins (r 3) ((r 2*r 1)^3) := h (.inl 9)
  have m : joins (r 2) ((r 3*r 4)^3) := h (.inl 10)
  have n : joins (r 4) ((r 3*r 2)^3) := h (.inl 11)
  have ties (i : I) (v : Name I) : joins (data x (.inr i)*r (idx i)) (data x v) := h (.inr (i,v))
  dsimp only [r] at a b c d e f g j k l m n
  by_cases u : joins (flux (x (.inl 0))) (flux (x (.inl 1)))
  · have p := Frame.symm (connect (Frame.symm a) j (Frame.symm u))
    have q := Frame.symm (connect (Frame.symm d) l (Frame.symm p))
    have y := Frame.symm (connect (Frame.symm f) n (Frame.symm q))
    have all : Frame.quiet r := by
      intro i z
      fin_cases i <;> fin_cases z <;>
        first | exact Frame.self _ | exact u | exact p | exact q | exact y |
          exact a | exact b | exact c | exact d | exact e | exact f |
          exact Frame.symm u | exact Frame.symm p | exact Frame.symm q | exact Frame.symm y |
          exact Frame.symm a | exact Frame.symm b | exact Frame.symm c |
          exact Frame.symm d | exact Frame.symm e | exact Frame.symm f
    have right (i : I) (w : Fin 5) : joins (data x (.inr i)) (r w) :=
      Frame.cancel (ties i (.inl w)) (all _ _)
    left
    rintro (v|v) (w|w)
    · exact all _ _
    · exact Frame.symm (right _ _)
    · exact right _ _
    exact Frame.cancel (ties _ _) (Frame.symm (right _ _))
  have v := mt (connect a g) u
  have w := mt (connect d k) v
  have z := mt (connect f m) w
  have tag : ∀ i, Active (r i) := by
    intro i
    fin_cases i
    · exact awake u
    · exact awake v
    · exact awake w
    · exact awake z
    · exact awake (fun j => z (Frame.symm j))
  have ok : Valid r := ⟨tag,a,b,c,d,e,f,g,j,k,l,m,n⟩
  obtain ⟨p,s⟩ := Frame.perm ok ⟨u,v,w,z⟩
  right
  refine ⟨p,recovery idx p x ?_⟩
  funext i
  cases i with
  | inl i => exact s _
  | inr i =>
    apply Frame.pin p (data x (.inr i)) (idx i)
    intro j
    rw [←s,←s]
    exact ties i (.inl j)

end KnotRoundTrip.Next.Universal.Small
