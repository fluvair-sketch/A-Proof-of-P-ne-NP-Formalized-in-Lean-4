import UGate
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.FreeGroup.Basic

/-! A noncommuting integral readout. Elementary upper unitriangular
operations act on integer columns. Only indices 0 through m are used.
The commutator order is X Y X⁻¹ Y⁻¹. -/
namespace KnotRoundTrip.Next.Brunnian
open Universal (Word value comm)
abbrev Column := ℕ → ℤ
abbrev Unitriangular := Equiv.Perm Column
def put (i j : ℕ) (a : ℤ) (v : Column) : Column := fun k =>
  if k=i then v k+a*v j else v k

theorem add (i j : ℕ) (ne : i≠j) (a b : ℤ) (v : Column) :
    put i j a (put i j b v)=put i j (a+b) v := by
  funext k
  by_cases e : k=i
  · subst k;simp [put,ne.symm];ring
  simp [put,e]

def elem (i j : ℕ) (a : ℤ) : Unitriangular :=
  if ne : i≠j then
    { toFun := put i j a, invFun := put i j (-a)
      left_inv := fun v => by rw [add i j ne,neg_add_cancel];funext k;simp [put]
      right_inv := fun v => by rw [add i j ne,add_neg_cancel];funext k;simp [put] }
  else 1

theorem apply {i j : ℕ} (ne : i≠j) (v : Column) (a : ℤ) : elem i j a v=put i j a v := by
  rw [elem,dite_eq_left ne];rfl
theorem inv {i j : ℕ} (ne : i≠j) (v : Column) (a : ℤ) :
    (elem i j a)⁻¹ v=put i j (-a) v := by rw [elem,dite_eq_left ne];rfl

theorem chain {i j k : ℕ} (h : i<j) (g : j<k) (a b : ℤ) :
    elem i j a*elem j k b*(elem i j a)⁻¹*(elem j k b)⁻¹=elem i k (a*b) := by
  apply Equiv.ext
  intro v
  have t := h.trans g
  change elem i j a (elem j k b ((elem i j a)⁻¹ ((elem j k b)⁻¹ v)))=_
  rw [apply h.ne,apply g.ne,inv h.ne,inv g.ne,apply t.ne]
  funext r
  by_cases u : r=i
  · subst r;simp [put,h.ne,h.ne.symm,g.ne,g.ne.symm,t.ne,t.ne.symm];ring
  by_cases w : r=j
  · subst r;simp [put,h.ne.symm,g.ne.symm,t.ne.symm]
  simp [put,u,w]

def next (i : ℕ) := elem i (i+1) 1
def basis (j : ℕ) : Column := fun k => if k=j then 1 else 0
theorem read {i j : ℕ} (h : i<j) (a : ℤ) : elem i j a (basis j) i=a := by
  rw [apply h.ne];simp [put,basis,h.ne]

theorem functor {I G H : Type} [Group G] [Group H] (g : G →* H) (p : I → G) (w : Word I) :
    g (value p w)=value (g ∘ p) w := by
  induction w with
  | nil => exact map_one _
  | cons e w ih =>
    change g (Universal.factor p e*value p w)=
      Universal.factor (g ∘ p) e*value (g ∘ p) w
    rw [map_mul,ih]
    rcases e with ⟨i,b⟩;cases b <;> simp [Universal.factor]

def groupWord (w : Word ℕ) : FreeGroup ℕ := value FreeGroup.of w
theorem map (w : Word ℕ) {G : Type} [Group G] (p : ℕ → G) :
    FreeGroup.lift p (groupWord w)=value p w := by
  rw [groupWord,functor]
  exact congrArg (fun f => value f w) (funext fun i => FreeGroup.lift_apply_of (x:=i) (f:=p))
end KnotRoundTrip.Next.Brunnian
