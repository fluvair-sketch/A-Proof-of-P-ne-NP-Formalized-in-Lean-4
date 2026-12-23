import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A discrete degree on the n-dimensional Boolean cube.
Order d means that any iterated difference of order >d vanishes,
with any setting of the untouched sites. Coordinates are processed
from the left. Negative degree is reserved for zero. -/
namespace KnotRoundTrip.Next.Cube
abbrev W := List Bool
variable {K : Type} [Field K]
abbrev Reading (K : Type) := W → K
def atBit (f : Reading K) (b : Bool) : Reading K := fun w => f (b::w)
def delta (f : Reading K) : Reading K := fun w => f (true::w)-f (false::w)

def Low : ℕ → ℤ → Reading K → Prop
  | 0,d,f => 0≤d ∨ f []=0
  | n+1,d,f => (∀ b, Low n d (atBit f b)) ∧ Low n (d-1) (delta f)

variable {n : ℕ} {d e : ℤ} {f g : Reading K}
theorem increase (h : Low n d f) (u : d≤e) : Low n e f := by
  induction n generalizing f d e with
  | zero => exact (show 0≤d ∨ f []=0 from h).imp_left (fun x => x.trans u)
  | succ n ih =>
    rw [Low] at h ⊢
    exact ⟨fun b => ih (h.1 b) u,ih h.2 (by omega)⟩

theorem zero (n : ℕ) (d : ℤ) : Low (K:=K) n d (fun _ => 0) := by
  induction n generalizing d with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [Low]
    exact ⟨fun _ => ih _,by change Low n (d-1) (fun _ => (0:K)-0);rw [sub_zero];exact ih _⟩

theorem constant (n : ℕ) (a : K) : Low n 0 (fun _ => a) := by
  induction n with
  | zero => exact Or.inl le_rfl
  | succ n ih =>
    rw [Low]
    exact ⟨fun _ => ih,by change Low n (0-1) (fun _ => a-a);rw [sub_self];exact zero _ _⟩

theorem add (a : Low n d f) (b : Low n d g) : Low n d (fun w => f w+g w) := by
  induction n generalizing d f g with
  | zero =>
    rw [Low] at a b ⊢
    rcases a with a|a
    · exact .inl a
    rcases b with b|b
    · exact .inl b
    exact .inr (by rw [a,b,add_zero])
  | succ n ih =>
    rw [Low] at a b ⊢
    refine ⟨fun v => ih (a.1 v) (b.1 v),?_⟩
    have eq : delta (fun w => f w+g w)=fun w => delta f w+delta g w := by
      funext w;unfold delta;ring
    rw [eq]
    exact ih a.2 b.2

theorem multiply (a : Low n d f) (b : Low n e g) : Low n (d+e) (fun w => f w*g w) := by
  induction n generalizing d e f g with
  | zero =>
    rw [Low] at a b ⊢
    rcases a with a|a
    · rcases b with b|b
      · exact .inl (by omega)
      exact .inr (by rw [b,mul_zero])
    · exact .inr (by rw [a,zero_mul])
  | succ n ih =>
    rw [Low] at a b ⊢
    refine ⟨fun v => ih (a.1 v) (b.1 v),?_⟩
    have eq : delta (fun w => f w*g w)=fun w =>
        delta f w*atBit g true w+atBit f false w*delta g w := by
      funext w;unfold delta atBit;ring
    rw [eq]
    exact add (increase (ih a.2 (b.1 true)) (by omega))
      (increase (ih (a.1 false) b.2) (by omega))

theorem subtract (a : Low n d f) (b : Low n d g) : Low n d (fun w => f w-g w) := by
  have h := multiply (constant n (-1:K)) b
  rw [zero_add] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using add a h

theorem all (n : ℕ) (f : Reading K) : Low n n f := by
  induction n generalizing f with
  | zero => exact Or.inl (by simp)
  | succ n ih =>
    rw [Low]
    exact ⟨fun _ => increase (ih _) (by omega),increase (ih _) (by omega)⟩

/-- Different orders are allowed, and so are repeated instruments.
The product vanishes only when a factor vanishes. -/
theorem bundle {I : Type} (s : Finset I) (v : I → Reading K) (k : I → ℕ)
    (bound : ∀ i∈s, Low n (k i) (v i)) :
    Low n (↑(∑ i∈s, k i) : ℤ) (fun w => ∏ i∈s, v i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant n (1:K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi,Nat.cast_add]
    exact multiply (bound _ (Finset.mem_insert_self _ _)) (ih fun j m => bound j (Finset.mem_insert_of_mem m))

end KnotRoundTrip.Next.Cube
