import SixPorts
import Residual

/-! # Joint addressing without a marginal branch bit

Given two fixed-size descriptions, make a square of addresses by varying
both shares. Each row and each column decodes to one copy of each request.
Nothing is claimed about a reader which combines the two blocks.
-/
namespace FourCorners
open EqualCode EqualReturn
open PNP.PrefixLanguage (Word)
variable {n : ℕ}

def row (d : Bool → Vector n) (u : Vector n) (i : Bool) :=
  if i then decode u (decode (d false) (d true)) else u

def col (d : Bool → Vector n) (u : Vector n) (j : Bool) := decode u (d j)

theorem recover (d : Bool → Vector n) (u : Vector n) (i j : Bool) :
    decode (row d u i) (col d u j) = d (i ^^ j) := by
  funext x
  cases i <;> cases j <;> simp only [row,col,decode,Bool.false_eq_true,ite_false,ite_true,
    Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true] <;>
    cases d false x <;> cases d true x <;> cases u x <;> rfl

def parent (d : Bool → Vector n) (u : Vector n) (F : Word) (i j : Bool) : LivePairs.Query :=
  (F,BalancedBlock.pack (duplex (row d u i) (col d u j)))

theorem footprint (d : Bool → Vector n) (u : Vector n) (F : Word) (i j v w : Bool) :
    Physical (parent d u F i j) (parent d u F v w) := shared _ _ _ _ F []

theorem row_fails (d : Bool → Vector n) (u : Vector n) (answer : Vector n → Bool)
    (flip : answer (d false) ≠ answer (d true)) :
    ¬ ∃ f : Vector n → Bool, ∀ i j, f (row d u i) = answer (decode (row d u i) (col d u j)) := by
  rintro ⟨f,h⟩
  have e := (h false false).symm.trans (h false true)
  rw [recover,recover] at e
  exact flip e

theorem col_fails (d : Bool → Vector n) (u : Vector n) (answer : Vector n → Bool)
    (flip : answer (d false) ≠ answer (d true)) :
    ¬ ∃ f : Vector n → Bool, ∀ i j, f (col d u j) = answer (decode (row d u i) (col d u j)) := by
  rintro ⟨f,h⟩
  have e := (h false false).symm.trans (h true false)
  rw [recover,recover] at e
  exact flip e

/-- No difference of marks is present in the schedule or the carrier
sizes of the decoded bits. A single cross-term is sufficient in the
actual output; this is not impossibility of joint processing. -/
theorem target (d : Bool → Vector n) (u : Vector n) (F : Word)
    (live : ∀ a b : Vector n, ∀ t, decode a b = d t →
       LiveFork.Forced (F,BalancedBlock.pack (duplex a b)) t) (i j : Bool) :
    LiveFork.Forced (parent d u F i j) (i ^^ j) := live _ _ _ (recover d u i j)
end FourCorners
