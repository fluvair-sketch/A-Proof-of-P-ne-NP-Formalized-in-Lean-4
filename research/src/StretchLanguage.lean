import StretchPad

/-! The row worker, phase, descriptor and clock do not change.
On an expanded input z = pair ruler p only the amount available
for the guard changes, to |z| cubed. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety
open BarrierRoundTrip (sigma_two)
variable {p y z c : Word} {q : Polynomial ℕ}

def atSize (L : ℕ) : Language := actualCompactQ 2 (Polynomial.C (L^3))
def expanded : Language := {z | pairSnd z∈atSize z.length}
def target (K : ℕ) : Language := enlarge K ⁻¹' expanded
def reshape (v : Word) := pair (pair (pairSnd (pairFst (pairFst v)))
  (pairSnd (pairFst v))) (pairSnd v)

theorem exact (L : ℕ) (p : Word) :
    p∈atSize L ↔ p∈dom ∧ ∃ c : Word, c.length≤L^3 ∧ Coast.Good body Shore.width p c := by
  constructor
  · rintro ⟨a,c,b,t⟩
    rw [Polynomial.eval_C] at b
    exact ⟨a,c,b,fun r h => (applies _ _ _).mpr ⟨a,t r h⟩⟩
  rintro ⟨a,c,b,t⟩
  exact ⟨a,c,by rw [Polynomial.eval_C];exact b,fun r h => ((applies _ _ _).mp (t r h)).2⟩

theorem packet (K : ℕ) (x : Word) : x∈target K ↔ x∈atSize (extent K x.length) := by
  change pairSnd (enlarge K x)∈atSize (enlarge K x).length ↔ _
  rw [volume,enlarge,pairSnd_pair]

theorem reshape_fp : reshape∈FP :=
  mem_FP_pair (mem_FP_pair
    (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)) pairSnd_mem_FP

theorem inside (d : Coast.Contract dom body Shore.width q) (z c : Word) :
    pair z c∈polyForallLang q (reshape ⁻¹' body) ↔
      pairSnd z∈dom ∧ Coast.Good body Shore.width (pairSnd z) c := by
  simp only [mem_polyForallLang,Set.mem_preimage,reshape,pairFst_pair,pairSnd_pair]
  constructor
  · intro h
    exact ⟨d.domain _ _ _ (h [] (Nat.zero_le _)),fun r l =>
      h r (by rw [l]
              exact (d.bound _).trans (polynomial_eval_mono_nat q
                ((pairSnd_length_le z).trans (by rw [pair_length];omega))))⟩
  rintro ⟨f,t⟩ r _
  by_cases a : r.length=Shore.width (pairSnd z)
  · exact t _ a
  exact d.off _ _ _ f a

theorem bound : expanded∈SigmaP 2 := by
  obtain ⟨q,d⟩ := contract
  have h : expanded=polyExistsLang (Polynomial.X^3) (polyForallLang q (reshape ⁻¹' body)) := by
    ext z
    change pairSnd z∈atSize z.length ↔ _
    rw [exact,mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X]
    simp_rw [inside d]
    constructor
    · rintro ⟨v,c,l,h⟩;exact ⟨c,l,v,h⟩
    rintro ⟨c,l,v,h⟩;exact ⟨v,c,l,h⟩
  rw [h]
  exact sigma_two _ _ (mem_P_preimage reshape_fp d.cheap)

theorem readable (eq : P = NP) : expanded∈P := compact_SigmaP_two_in_P_under_collapse eq bound

theorem original_sub (K : ℕ) : Q⊆target K := by
  intro x v
  obtain ⟨d,c,l,t⟩ := (original x).mp v
  rw [packet,exact]
  exact ⟨d,c,l.trans (Nat.pow_le_pow_left (by unfold extent;omega) _),t⟩

end
end KnotRoundTrip.Next.Shore.Stretch
