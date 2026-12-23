import OwnCubeCommon

/-! Encode a certificate that a specified list of rows is contained
in *some one* minimal obstruction. A certificate contains one short
code per listed row. No core appears in the input data. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

def Extend (p : W) (S : List W) := ∃ T, Core p T ∧ S.toFinset⊆T

def page (u : W) := pairFst u
def count (u : W) := (pairFst (pairSnd u)).length
def data (u : W) := pairSnd (pairSnd u)
def line (u : W) (i : ℕ) := row (Shore.width (page u)) (data u) i

def stride (p : W) := 2*p.length^3+2
def copy (u b : W) (i : ℕ) := pairFst (row (stride (page u)) b i)

def allowed (u b r : W) :=
  r.length=Shore.width (page u) ∧ ∀ i<count u,
    r=line u i ∨ demand (page u) (copy u b i) r

def privateRows (u b : W) :=
  ∀ i<count u, (copy u b i).length≤(page u).length^3 ∧
    ¬demand (page u) (copy u b i) (line u i) ∧ allowed u b (line u i)

def blocked (u b : W) :=
  ∀ c : W, c.length≤(page u).length^3 → ∃ r : W, allowed u b r ∧ ¬demand (page u) c r

def certificate (u b : W) := privateRows u b ∧ blocked u b

def budget : Polynomial ℕ :=
  (Polynomial.C 2*Polynomial.X^3+Polynomial.C 2)*Polynomial.X

def Possible (u : W) := ∃ b : W, b.length≤budget.eval u.length ∧ certificate u b

end
end CoastlineQ.Own.Cube.Bundle
