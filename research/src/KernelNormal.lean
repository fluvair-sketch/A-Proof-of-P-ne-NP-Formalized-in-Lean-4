import HierarchyCollapse
import LocalNatural

/-! A Cauchy normal form for the second existential level, on ordinary
inputs. The table has a built-in diagonal. A counterexample to the
universal check adds just one extra live cell. No hard point is used. -/
namespace BarrierRoundTrip.KernelNormal
open Complexity Weave.OddCube
open scoped Classical
noncomputable section

abbrev W := List Bool
def extra : Corner := (false,false,true)

def gate (R : Language) (i j : Corner) : Language :=
  {t | i = j ∨ (i = origin ∧ j = extra ∧ t ∉ R)}

theorem gate_P {R : Language} (h : R ∈ P) (i j : Corner) : gate R i j ∈ P := by
  have test : FPPred (fun z => z ∈ R) := exists_decisionFn_of_mem_P h
  exact FPPred.mem_P ((FPPred.const (i = j)).or ((FPPred.const (i = origin)).and
    ((FPPred.const (j = extra)).and test.not)))

def mask (p : Polynomial ℕ) (R : Language) (u : W) : LocalNatural.Block :=
  fun i j => decide (u ∈ polyExistsLang p (gate R i j))

theorem cell (p : Polynomial ℕ) (R : Language) (u : W) (i j : Corner) :
    mask p R u i j = true ↔
      i = j ∨ (i = origin ∧ j = extra ∧ u ∉ polyForallLang p R) := by
  rw [mask, decide_eq_true_eq]
  constructor
  · rintro ⟨v,bound,yes|⟨hi,hj,fail⟩⟩
    · exact Or.inl yes
    · exact Or.inr ⟨hi,hj,fun all => fail (all v bound)⟩
  · rintro (same|⟨hi,hj,no⟩)
    · exact ⟨[],Nat.zero_le _,Or.inl same⟩
    · rw [mem_polyForallLang] at no
      push Not at no
      obtain ⟨v,bound,fail⟩ := no
      exact ⟨v,bound,Or.inr ⟨hi,hj,fail⟩⟩

theorem check {f : Filling} (hf : Odd f) (p : Polynomial ℕ) (R : Language) (u : W) :
    LocalNatural.total f (mask p R u) = 1 ↔ u ∈ polyForallLang p R := by
  rw [LocalNatural.accept_iff hf]
  constructor
  · intro odd
    by_contra bad
    have column : (fun i => mask p R u i extra) =
        fun i => decide (i = extra ∨ i = origin) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [cell,decide_eq_true_eq]
      simp only [bad,not_false_eq_true, and_true]
    have contradictionHere := odd extra
    rw [column] at contradictionHere
    exact Bool.false_ne_true contradictionHere
  · intro all j
    have column : (fun i => mask p R u i j) = fun i => decide (i = j) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [cell,decide_eq_true_eq]
      simp [all]
    rw [column]
    rcases j with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl

/-- This is an input-dependent template with one existentially projected
off-diagonal gate. It is not the claim that every panel is a legal Square. -/
def stack (f : Filling) (p q : Polynomial ℕ) (R : Language) : Language :=
  {x | ∃ a : W, a.length ≤ p.eval x.length ∧
    LocalNatural.total f (mask q R (pair x a)) = 1}

theorem stack_eq {f : Filling} (hf : Odd f) (p q : Polynomial ℕ) (R : Language) :
    stack f p q R = polyExistsLang p (polyForallLang q R) := by
  ext x
  simp only [stack,Set.mem_ofPred_eq,mem_polyExistsLang,check hf]

theorem normal_form {f : Filling} (hf : Odd f) (L : Language) :
    L ∈ SigmaP 2 ↔ ∃ p q R, R ∈ P ∧ L = stack f p q R := by
  rw [show 2=1+1 by rfl,SigmaP_succ,PiP_one]
  constructor
  · rintro ⟨p,_,⟨q,R,rflP,rfl⟩,rfl⟩
    exact ⟨p,q,R,rflP,(stack_eq hf _ _ _).symm⟩
  · rintro ⟨p,q,R,h,rfl⟩
    exact ⟨p,_,⟨q,R,h,rfl⟩,stack_eq hf p q R⟩

theorem returns_to_P {f : Filling} (hf : Odd f) (equal : P = NP)
    (p q : Polynomial ℕ) {R : Language} (h : R ∈ P) : stack f p q R ∈ P := by
  rw [← collapse_levels equal 2,stack_eq hf]
  exact sigma_two p q h
end
end BarrierRoundTrip.KernelNormal

#print axioms BarrierRoundTrip.KernelNormal.gate_P
#print axioms BarrierRoundTrip.KernelNormal.check
#print axioms BarrierRoundTrip.KernelNormal.normal_form
#print axioms BarrierRoundTrip.KernelNormal.returns_to_P
