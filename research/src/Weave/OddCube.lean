import Std

/-!
Binary translation convolution on the eight corners. The square proof pairs
opposite off-diagonal blocks, not individual assignments of the eight bits.
-/
namespace Weave.OddCube

abbrev Corner := Bool × Bool × Bool
abbrev Filling := Corner → Bool

def bitXor (a b : Bool) : Bool := a != b
local infixl:60 " ⊻ " => bitXor

def origin : Corner := (false, false, false)

def add (x y : Corner) : Corner :=
  (x.1 ⊻ y.1, x.2.1 ⊻ y.2.1, x.2.2 ⊻ y.2.2)

private def twoSum (f : Bool → Bool) : Bool := f false ⊻ f true

private def splitSum {α : Type} (s : (α → Bool) → Bool)
    (f : Bool × α → Bool) : Bool :=
  s (fun x => f (false, x)) ⊻ s (fun x => f (true, x))

def parity (f : Filling) : Bool := splitSum (splitSum twoSum) f

def Odd (f : Filling) : Prop := parity f = true

def delta (x : Corner) : Bool := x == origin

def entry (f : Filling) (v x : Corner) : Bool := f (add v x)

/-- Relative filling: `(f ∗ g)(v) = XOR_x f(x) g(x + v)`. -/
def conv (f g : Filling) (v : Corner) : Bool :=
  parity (fun x => f x && g (add x v))

private theorem xorComm (a b : Bool) : a ⊻ b = b ⊻ a := by
  cases a <;> cases b <;> rfl

private theorem xorShuffle (a b c d : Bool) :
    (a ⊻ b) ⊻ (c ⊻ d) = (a ⊻ c) ⊻ (b ⊻ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xorDiag (a b c : Bool) : (a ⊻ b) ⊻ (b ⊻ c) = a ⊻ c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem andComm (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

/- A fold commutes with any other XOR-linear fold. In a symmetric array,
   this lets us cancel the two off-diagonal blocks after transposition. -/
private structure SumLaws {α : Type} (s : (α → Bool) → Bool) : Prop where
  linear : ∀ (f g : α → Bool), s (fun x => f x ⊻ g x) = s f ⊻ s g
  swap : ∀ (β : Type) (t : (β → Bool) → Bool),
    (∀ (f g : β → Bool), t (fun y => f y ⊻ g y) = t f ⊻ t g) →
    ∀ (h : α → β → Bool), s (fun x => t (fun y => h x y)) =
      t (fun y => s (fun x => h x y))
  diag : ∀ (h : α → α → Bool), (∀ x y, h x y = h y x) →
    s (fun x => s (fun y => h x y)) = s (fun x => h x x)

private theorem twoLaws : SumLaws twoSum := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g
    exact xorShuffle (f false) (g false) (f true) (g true)
  · intro β t ht h
    exact (ht (h false) (h true)).symm
  · intro h symm
    change (h false false ⊻ h false true) ⊻ (h true false ⊻ h true true) =
      h false false ⊻ h true true
    rw [symm true false, xorDiag]

private theorem splitLaws {α : Type} {s : (α → Bool) → Bool}
    (hs : SumLaws s) : SumLaws (splitSum s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g
    unfold splitSum
    rw [hs.linear (fun x => f (false, x)) (fun x => g (false, x)),
        hs.linear (fun x => f (true, x)) (fun x => g (true, x)), xorShuffle]
  · intro β t ht h
    unfold splitSum
    rw [hs.swap β t ht (fun x y => h (false, x) y),
        hs.swap β t ht (fun x y => h (true, x) y)]
    exact (ht (fun y => s (fun x => h (false, x) y))
              (fun y => s (fun x => h (true, x) y))).symm
  · intro h symm
    have cross : s (fun x => s (fun y => h (true, x) (false, y))) =
        s (fun x => s (fun y => h (false, x) (true, y))) := by
      rw [hs.swap α s hs.linear (fun x y => h (true, x) (false, y))]
      apply congrArg s
      funext y
      apply congrArg s
      funext x
      exact symm (true, x) (false, y)
    have d (i : Bool) : s (fun x => s (fun y => h (i, x) (i, y))) =
        s (fun x => h (i, x) (i, x)) :=
      hs.diag (fun x y => h (i, x) (i, y)) (fun x y => symm (i, x) (i, y))
    unfold splitSum
    rw [hs.linear (fun x => s (fun y => h (false, x) (false, y)))
                  (fun x => s (fun y => h (false, x) (true, y))),
        hs.linear (fun x => s (fun y => h (true, x) (false, y)))
                  (fun x => s (fun y => h (true, x) (true, y))),
        cross, xorDiag, d false, d true]

private theorem cubeLaws : SumLaws parity := splitLaws (splitLaws twoLaws)

theorem parity_xor (f g : Filling) :
    parity (fun x => f x ⊻ g x) = parity f ⊻ parity g := cubeLaws.linear f g

private theorem parity_mul (b : Bool) (g : Filling) :
    parity (fun x => b && g x) = (b && parity g) := by
  cases b <;> rfl

theorem parity_mul_right (g : Filling) (b : Bool) :
    parity (fun x => g x && b) = (parity g && b) := by
  have h : (fun x => g x && b) = (fun x => b && g x) :=
    funext (fun x => andComm (g x) b)
  rw [h, parity_mul, andComm]

private theorem tripleEq {a b c d e f : Bool} (ha : a = d) (hb : b = e) (hc : c = f) :
    (a, b, c) = (d, e, f) := by rw [ha, hb, hc]

theorem add_comm (x y : Corner) : add x y = add y x :=
  tripleEq (xorComm x.1 y.1) (xorComm x.2.1 y.2.1) (xorComm x.2.2 y.2.2)

theorem add_left_cancel (x v : Corner) : add x (add x v) = v := by
  have h (a b : Bool) : a ⊻ (a ⊻ b) = b := by cases a <;> cases b <;> rfl
  exact tripleEq (h x.1 v.1) (h x.2.1 v.2.1) (h x.2.2 v.2.2)

theorem add_right_cancel (x v : Corner) : add (add x v) v = x := by
  rw [add_comm (add x v) v, add_comm x v, add_left_cancel]

theorem add_swap (x y v : Corner) : add x (add y v) = add y (add x v) := by
  have h (a b c : Bool) : a ⊻ (b ⊻ c) = b ⊻ (a ⊻ c) := by
    cases a <;> cases b <;> cases c <;> rfl
  exact tripleEq (h x.1 y.1 v.1) (h x.2.1 y.2.1 v.2.1) (h x.2.2 y.2.2 v.2.2)

private theorem twoShift (b : Bool) (f : Bool → Bool) :
    twoSum (fun x => f (x ⊻ b)) = twoSum f := by
  cases b
  · rfl
  · exact xorComm (f true) (f false)

private theorem splitShift {α : Type} (s : (α → Bool) → Bool) (t : α → α)
    (ht : ∀ f : α → Bool, s (fun x => f (t x)) = s f)
    (b : Bool) (f : Bool × α → Bool) :
    splitSum s (fun x => f (x.1 ⊻ b, t x.2)) = splitSum s f := by
  unfold splitSum
  rw [ht (fun y => f (false ⊻ b, y)), ht (fun y => f (true ⊻ b, y))]
  cases b
  · rfl
  · exact xorComm (s (fun x => f (true, x))) (s (fun x => f (false, x)))

theorem parity_translate (v : Corner) (f : Filling) :
    parity (fun x => f (add x v)) = parity f :=
  splitShift (splitSum twoSum) (fun y => (y.1 ⊻ v.2.1, y.2 ⊻ v.2.2))
    (splitShift twoSum (fun z => z ⊻ v.2.2) (twoShift v.2.2) v.2.1) v.1 f

theorem conv_comm (f g : Filling) : conv f g = conv g f := by
  funext v
  unfold conv
  rw [← parity_translate v (fun x => f x && g (add x v))]
  apply congrArg parity
  funext x
  rw [add_right_cancel, andComm]

theorem entry_symm (f : Filling) (v x : Corner) : entry f v x = entry f x v :=
  congrArg f (add_comm v x)

/-- Equivalently, `conv f` acts by the symmetric matrix `B_f[v,x] = f(v+x)`. -/
theorem conv_apply (f g : Filling) (v : Corner) :
    conv f g v = parity (fun x => entry f v x && g x) := by
  rw [conv_comm f g]
  unfold conv entry
  apply congrArg parity
  funext x
  rw [add_comm x v, andComm]

theorem conv_xor_right (f g h : Filling) :
    conv f (fun x => g x ⊻ h x) = (fun v => conv f g v ⊻ conv f h v) := by
  funext v
  unfold conv
  rw [← parity_xor]
  apply congrArg parity
  funext x
  cases f x <;> rfl

theorem conv_xor_left (f g h : Filling) :
    conv (fun x => f x ⊻ g x) h = (fun v => conv f h v ⊻ conv g h v) := by
  rw [conv_comm _ h, conv_xor_right, conv_comm h f, conv_comm h g]

theorem conv_const (f : Filling) (b : Bool) :
    conv f (fun _ => b) = (fun _ => parity f && b) := by
  funext v
  exact parity_mul_right f b

theorem conv_true {f : Filling} (hf : Odd f) :
    conv f (fun _ => true) = (fun _ => true) := by
  unfold Odd at hf
  rw [conv_const, hf] <;> rfl

/-- The mixed terms cancel, leaving only the parity times the input. -/
theorem conv_square (f g : Filling) :
    conv f (conv f g) = (fun v => parity f && g v) := by
  funext v
  let H : Corner → Corner → Bool := fun x y => f x && (f y && g (add y (add x v)))
  have hs (x y : Corner) : H x y = H y x := by
    have swapAnd (a b c : Bool) : (a && (b && c)) = (b && (a && c)) := by
      cases a <;> cases b <;> rfl
    unfold H
    rw [add_swap y x v, swapAnd]
  calc
    conv f (conv f g) v = parity (fun x => parity (fun y => H x y)) := by
      unfold conv
      apply congrArg parity
      funext x
      exact (parity_mul (f x) (fun y => f y && g (add y (add x v)))).symm
    _ = parity (fun x => H x x) := cubeLaws.diag H hs
    _ = parity (fun x => f x && g v) := by
      apply congrArg parity
      funext x
      unfold H
      rw [add_left_cancel]
      cases f x <;> rfl
    _ = (parity f && g v) := parity_mul_right f (g v)

theorem conv_involutive {f : Filling} (hf : Odd f) (g : Filling) :
    conv f (conv f g) = g := by
  unfold Odd at hf
  rw [conv_square, hf] <;> rfl

/-- Given one odd endpoint and the relative filling, recover the other endpoint. -/
theorem conv_eq_iff {f g c : Filling} (hf : Odd f) : conv f g = c ↔ conv f c = g := by
  constructor
  · intro h
    rw [← h, conv_involutive hf]
  · intro h
    rw [← h, conv_involutive hf]

theorem conv_cancel_left {f g h : Filling} (hf : Odd f) (e : conv f g = conv f h) :
    g = h := by
  have he := congrArg (conv f) e
  rw [conv_involutive hf, conv_involutive hf] at he
  exact he

theorem conv_cancel_right {f g h : Filling} (hf : Odd f) (e : conv g f = conv h f) :
    g = h := by
  rw [conv_comm g f, conv_comm h f] at e
  exact conv_cancel_left hf e

theorem delta_conv (f : Filling) : conv delta f = f := by
  have zero (a : Bool) : a ⊻ false = a := by cases a <;> rfl
  have zero' (a : Bool) : false ⊻ a = a := by cases a <;> rfl
  funext v
  have ho : add origin v = v := tripleEq (zero' v.1) (zero' v.2.1) (zero' v.2.2)
  change ((f (add origin v) ⊻ false) ⊻ false) ⊻ false = f v
  rw [ho, zero, zero, zero]

theorem conv_self {f : Filling} (hf : Odd f) : conv f f = delta := by
  have h := conv_involutive hf delta
  rw [conv_comm f delta, delta_conv] at h
  exact h

theorem conv_eq_delta_iff {f : Filling} (hf : Odd f) (g : Filling) :
    conv f g = delta ↔ f = g := by
  constructor
  · intro h
    exact conv_cancel_left hf ((conv_self hf).trans h.symm)
  · intro h
    rw [← h]
    exact conv_self hf

end Weave.OddCube
