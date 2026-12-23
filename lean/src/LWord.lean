import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Artin relation alone gives an alternating representative of the
correct length. Our two-symbol alphabet is A=σ₁ and B=σ₂⁻¹. Thus a
negative second crossing has its own letter, not an unspecified sign. -/
namespace KnotRoundTrip.Next.JointLink
namespace Artin
variable {G : Type} [Group G]

def run (a b : G) (w : List Bool) : G :=
  (w.map (fun t => if t then a else b⁻¹)).prod
def mirror (w : List Bool) := w.reverse.map (!·)
def delta (a b : G) := a*b*a
def relation (a b : G) := a*b*a=b*a*b

theorem joined (a b : G) (u v : List Bool) : run a b (u++v)=run a b u * run a b v :=
  by simp [run]
theorem pos (a b : G) (n : ℕ) : run a b (List.replicate n true)=a^n := by
  simp [run,List.prod_replicate]
theorem neg (a b : G) (n : ℕ) : run a b (List.replicate n false)=(b^n)⁻¹ := by
  simp [run,List.prod_replicate,inv_pow]

variable {a b : G}

theorem left (h : relation a b) : delta a b * a = b*delta a b := by
  unfold delta
  conv_lhs => rw [show a*b*a=b*a*b from h]
  group

theorem right (h : relation a b) : delta a b * b=a*delta a b := by
  unfold delta
  conv_rhs => rw [show a*b*a=b*a*b from h]
  group

theorem swap (h : relation a b) (w : List Bool) :
    (run a b w)⁻¹=delta a b * run a b (mirror w) * (delta a b)⁻¹ := by
  have u : delta a b*b⁻¹=a⁻¹*delta a b := by
    calc
      _ = a⁻¹*(a*delta a b)*b⁻¹ := by group
      _ = _ := by rw [← right h];group
  induction w with
  | nil => simp [run,mirror]
  | cons c w ih =>
    rw [show mirror (c::w)=mirror w++[!c] by simp [mirror],joined,
      show run a b (c::w)=run a b [c]*run a b w from joined _ _ [c] w,mul_inv_rev,ih]
    have localize (t : Bool) :
        (run a b [t])⁻¹=delta a b * run a b [!t] * (delta a b)⁻¹ := by
      cases t
      · change (b⁻¹*1)⁻¹=delta a b*(a*1)*(delta a b)⁻¹
        rw [mul_one,mul_one,left h];group
      · change (a*1)⁻¹=delta a b*(b⁻¹*1)*(delta a b)⁻¹
        rw [mul_one,mul_one,u];group
    rw [localize c];group

theorem through (h : relation a b) (n : ℕ) :
    (a*b)*(a^n)⁻¹=(b^n)⁻¹*(a*b) := by
  have e : (a*b)*a^n=b^n*(a*b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (a*b*a^n)*a := by group
        _ = b^n*(a*b*a) := by rw [ih];group
        _ = _ := by rw [show a*b*a=b*a*b from h];group
  calc
    _ = (b^n)⁻¹*(b^n*(a*b))*(a^n)⁻¹ := by group
    _ = _ := by rw [← e];group

theorem slide (h : relation a b) (n : ℕ) :
    b⁻¹*a^n*b=a*b^n*a⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : b⁻¹*a*b=a*b*a⁻¹ := by
      calc
        _ = b⁻¹*(a*b*a)*a⁻¹ := by group
        _ = _ := by rw [show a*b*a=b*a*b from h];group
    calc
      _ = b⁻¹*a^n*b*(b⁻¹*a*b) := by group
      _ = _ := by rw [ih,e];group

theorem connector (h : relation a b) (n : ℕ) :
    b⁻¹*(a^(n+1))⁻¹*b*delta a b = a*(b^n)⁻¹*a := by
  calc
    _ = (b⁻¹*a^(n+1)*b)⁻¹*delta a b := by group
    _ = _ := by rw [slide h];unfold delta;group

theorem exit (h : relation a b) :
    (delta a b)⁻¹*b*a⁻¹=b⁻¹*(a^2)⁻¹ := by
  rw [show delta a b=b*a*b from h];group

end Artin
end KnotRoundTrip.Next.JointLink
