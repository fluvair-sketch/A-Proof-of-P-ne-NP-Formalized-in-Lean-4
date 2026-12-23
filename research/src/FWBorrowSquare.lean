import FWBorrowIssued

/-! If the disjunction survives, every cell is necessary on the original
    checker. A missing cell could be toggled without affecting any check,
    contradicting uniqueness. No shared physical history is inferred. -/
namespace FinalWeave.Borrow
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant
open CoastlineQ.Own.Cube (Fault)
open Cube.Pinned (GoodAt)
open ShoreGuard
open Backward (view see)
open scoped Classical
noncomputable section
variable {j l t : ℕ} {A : TM j} {C D : RawCircuit} {x y : Bits}

def toggle (a b : Bool) : Decoder :=
  fun u v => if u=a ∧ v=b then !(u || v) else (u || v)

theorem indispensable (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y) (passes : test (Select.packet A l) C D x y)
    (a b : Bool) :
    let P := Select.packet A l
    (∃ r ∈ rows P, GoodAt P (together P C D) r ∧
      ¬GoodAt P (view P (output C D (toggle a b))) r) ∧
    ∃ (i : ℕ) (m : Meta P.D.toTM.Q) (u : Addr) (v : Ink),
      inv P C i m u v=a ∧ inv P D i m u v=b := by
  intro P
  have ok := (coverage real one other Bool.or).mpr ⟨rfl,passes⟩
  have before : ∀ r∈rows P, GoodAt P (together P C D) r := (check_rows P _).mpr ok
  have fail : ¬∀ r∈rows P, GoodAt P (view P (output C D (toggle a b))) r := by
    intro flawless
    have eq := only_or real one other ((check_rows P _).mp flawless)
    have cell := congrFun (congrFun eq a) b
    cases a <;> cases b <;> simp [toggle] at cell
  constructor
  · push Not at fail
    obtain ⟨r,h,bad⟩ := fail
    exact ⟨r,h,before r h,bad⟩
  by_contra! absent
  apply fail
  have same : view P (output C D (toggle a b))=together P C D := by
    funext i m u v
    rw [reads_or]
    apply Bool.eq_iff_iff.mpr
    rw [see]
    change toggle a b (inv P C i m u v) (inv P D i m u v)=true ↔ _
    rw [toggle,ite_eq_right (fun h => absent i m u v h.1 h.2)]
  rw [same]
  exact before

theorem odd (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y) {f : Decoder}
    (ok : baseSafe (Select.packet A l) (output C D f)) :
    (f false false ^^ f true false ^^ f false true ^^ f true true)=true ∧
    ¬∃ g h : Bool → Bool, ∀ a b, f a b=(g a ^^ h b) := by
  rw [only_or real one other ok]
  refine ⟨rfl,?_⟩
  rintro ⟨g,h,eq⟩
  have flat := (by decide : ∀ i j k m : Bool,
    ((i ^^ k) ^^ (j ^^ k)) = ((i ^^ m) ^^ (j ^^ m))) (g false) (g true) (h false) (h true)
  rw [←eq,←eq,←eq,←eq] at flat
  exact Bool.false_ne_true flat.symm

end
end FinalWeave.Borrow
#print axioms FinalWeave.Borrow.indispensable
#print axioms FinalWeave.Borrow.odd
