import MobiusEndpoint

/-! # Alternating colors of observation names

A quotient edge is always realized by one physical edge. Consecutive
edges can use DIFFERENT representatives of the intermediate name. This
is not a closed computation on one physical input.
-/
namespace QuotientWalk
open scoped Classical
noncomputable section
variable {X Y : Type}

structure Machine (X : Type) where
  J : Bool → X → X
  inv : ∀ a x, J a (J a x) = x
  solo : Bool → X → Bool
  shade : ∀ a x, solo a (J a x) ≠ solo a x

variable (M : Machine X) (W : X → Y)

inductive Walk : Y → List Bool → Y → Prop where
  | stay (y) : Walk y [] y
  | step (x : X) (a : Bool) {w : List Bool} {z : Y} :
      Walk (W (M.J a x)) w z → Walk (W x) (a::w) z

def Bicolor := ∃ d : Y → Bool, ∀ x a, d (W (M.J a x)) ≠ d (W x)

def Odd := ∃ y w, Walk M W y w y ∧ w.length % 2 = 1

variable {M W}

theorem link (M : Machine X) (W : X → Y) (x : X) (a : Bool) :
    Walk M W (W x) [a] (W (M.J a x)) := .step x a (.stay _)

theorem join {u v z : Y} {s t} (p : Walk M W u s v) (q : Walk M W v t z) :
    Walk M W u (s++t) z := by
  induction p with
  | stay => exact q
  | step x a _ ih => exact .step x a (ih q)

theorem reverse {u v : Y} {s} (p : Walk M W u s v) : Walk M W v s.reverse u := by
  induction p with
  | stay => exact .stay _
  | step x a _ ih =>
    rw [List.reverse_cons]
    have one := link M W (M.J a x) a
    rw [M.inv] at one
    exact join ih one

theorem parity {u v : Y} {w} (p : Walk M W u w v) (d : Y → Bool)
    (rule : ∀ x a, d (W (M.J a x)) ≠ d (W x)) :
    d u ≠ d v ↔ w.length%2=1 := by
  induction p with
  | stay => simp
  | step x a _ ih =>
    have e := rule x a
    rw [List.length_cons]
    have bool : ∀ a b c : Bool, b ≠ a → (a ≠ c ↔ ¬ b ≠ c) := by decide
    rw [bool _ _ _ e,ih]
    omega

def Reach (M : Machine X) (W : X → Y) (y : Y) (u : Y) := ∃ w, Walk M W u w y

private def pick (S : Y → Prop) (h : ∃ y, S y) := h.choose
private def origin (M : Machine X) (W : X → Y) (y : Y) :=
  pick (Reach M W y) ⟨y,[],.stay y⟩

private theorem reach_origin (M : Machine X) (W : X → Y) (y : Y) :
    ∃ w, Walk M W (origin M W y) w y := by
  have h : ∃ u, Reach M W y u := ⟨y,[],.stay y⟩
  exact h.choose_spec

private theorem same_origin {u v : Y} {w} (p : Walk M W u w v) :
    origin M W u = origin M W v := by
  have e : Reach M W u = Reach M W v := by
    funext z
    apply propext
    constructor
    · rintro ⟨_,h⟩;exact ⟨_,join h p⟩
    · rintro ⟨_,h⟩;exact ⟨_,join h (reverse p)⟩
  unfold origin
  exact (by
    have same (A B : Y → Prop) (ha : ∃ a, A a) (hb : ∃ b, B b) (eq : A=B) :
        pick A ha = pick B hb := by subst B;rfl
    exact same _ _ _ _ e)

/-- No finiteness or connectedness assumption on the space of names. -/
theorem iff_odd (M : Machine X) (W : X → Y) : ¬ Bicolor M W ↔ Odd M W := by
  constructor
  · intro no
    by_contra none
    choose P hp using reach_origin M W
    apply no
    refine ⟨fun y => decide ((P y).length%2=1),?_⟩
    intro x a eq
    have same := decide_eq_decide.mp eq
    have f := link M W x a
    have back := reverse (hp (W (M.J a x)))
    rw [← same_origin f] at back
    have cycle := join (join (hp (W x)) f) back
    apply none
    refine ⟨_,_,cycle,?_⟩
    rw [List.length_append,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    omega
  · rintro ⟨y,w,p,h⟩ ⟨d,rule⟩
    exact (parity p d rule).mpr h rfl
end
end QuotientWalk
