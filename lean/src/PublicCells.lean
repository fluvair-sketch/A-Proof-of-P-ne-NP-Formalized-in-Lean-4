import FullAccess
import CoLevel

/-! Positive counterpart of the obstruction. A uniform P procedure for
the two addressed cells, not for the rest of the table, already puts the
length language in NP ∩ coNP. Small nonuniform slices do not imply this. -/
namespace BarrierRoundTrip.Guarded
open Complexity OracleDiagonal
open scoped Classical
noncomputable section
variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

def cellWord (B : BooleanOracle) (b : Bool) : Language :=
  {w | B (Wiring.head b ++ w) = true}

def tests (B : BooleanOracle) (b : Bool) : Language :=
  {z | (pairSnd z).length = (pairFst z).length ∧ pairSnd z ∈ cellWord B b}

theorem tests_P {B : BooleanOracle} {b : Bool} (small : cellWord B b ∈ P) :
    tests B b ∈ P := by
  have left := UnaryFn.length pairFst_mem_FP
  have right := UnaryFn.length pairSnd_mem_FP
  have len : FPPred (fun z => (pairSnd z).length = (pairFst z).length) :=
    ((FPPred.le right left).and (FPPred.le left right)).of_iff (fun _ => le_antisymm_iff.symm)
  have test : FPPred (fun z => z ∈ cellWord B b) := exists_decisionFn_of_mem_P small
  exact FPPred.mem_P (len.and (test.comp pairSnd_mem_FP))

theorem meaning (i : ι) (A : Oracle K) (b : Bool) (x : W) :
    x ∈ polyExistsLang Polynomial.X (tests (base i A) b) ↔ (A x.length).label = b := by
  simp only [mem_polyExistsLang,Polynomial.eval_X,tests,cellWord,Set.mem_ofPred_eq,
    pairFst_pair,pairSnd_pair,base]
  simp only [Wiring.exact_witness]
  constructor
  · rintro ⟨w,_,h,_⟩;exact h
  · intro h
    exact ⟨Wiring.key A x.length,by simp [Wiring.key],h,rfl⟩

theorem explicit_positive (i : ι) (A : Oracle K) (hp : cellWord (base i A) true ∈ P) :
    Relative.target A ∈ NP := by
  have eq : Relative.target A = polyExistsLang Polynomial.X (tests (base i A) true) :=
    Set.ext fun x => (meaning i A true x).symm
  rw [eq]
  exact exists_bound _ (tests_P hp)

theorem explicit_negative (i : ι) (A : Oracle K) (hn : cellWord (base i A) false ∈ P) :
    (Relative.target A)ᶜ ∈ NP := by
  have eq : (Relative.target A)ᶜ = polyExistsLang Polynomial.X (tests (base i A) false) := by
    ext x
    rw [meaning]
    change (¬(A x.length).label = true) ↔ (A x.length).label = false
    cases (A x.length).label <;> decide
  rw [eq]
  exact exists_bound _ (tests_P hn)

theorem if_public (i : ι) (A : Oracle K) (easy : ∀ b, cellWord (base i A) b ∈ P) :
    Relative.target A ∈ NP ∩ coNP ∧ (P = NP → Relative.target A ∈ P) := by
  have a := explicit_positive i A (easy true)
  exact ⟨⟨a,explicit_negative i A (easy false)⟩,fun eq => eq.symm ▸ a⟩

theorem neither (i : ι) (A : Oracle K) (out : Relative.target A ∉ PH) :
    ∀ b, cellWord (base i A) b ∉ P := by
  intro b h
  apply out
  cases b
  · exact SigmaP_subset_PH 2 (CoLevel.side (show Relative.target A ∈ coNP from
      explicit_negative i A h))
  · exact SigmaP_subset_PH 1 (by rw [sigma_one];exact explicit_positive i A h)

end
end BarrierRoundTrip.Guarded
#print axioms BarrierRoundTrip.Guarded.meaning
#print axioms BarrierRoundTrip.Guarded.if_public
#print axioms BarrierRoundTrip.Guarded.neither
