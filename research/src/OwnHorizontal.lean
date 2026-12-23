import OwnDistribution

/-! Select the common time set once per packet. Competitors see
the whole finite set before they choose their own circuits. No
sampler or algorithmic access to the minimizing collection is assumed. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section
namespace Distribution
variable {X Y : Type} {U : Finset X} {good : Y → Prop}
  {cost : Y → ℕ} {hit : Y → X → Prop} {s t : Finset Y} {h b k : ℕ}

theorem ratio (stable : Stable U good cost hit h b s) (positive : 0<b)
    (v : valid good t) (price : bill cost t≤b) (low : h*bill cost t≤k*b) :
    (keep hit U s).card≤2^k*(keep hit (keep hit U s) t).card := by
  have u := stable.bound t v price
  apply (Nat.pow_le_pow_iff_left positive.ne').mp
  apply u.trans
  rw [mul_pow,←pow_mul,Nat.mul_comm (2^(k*b))]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) low)

theorem also (stable : Stable U good cost hit h b s) (positive : 0<b)
    (v : valid good t) (price : bill cost t≤b) :
    (keep hit (keep hit U s) t).Nonempty := by
  have q := stable.bound t v price
  rw [←Finset.card_pos]
  by_contra! e
  have z := Nat.eq_zero_of_le_zero e
  rw [z,zero_pow positive.ne',Nat.zero_mul] at q
  exact Nat.not_le_of_lt (pow_pos (Finset.card_pos.mpr stable.inhabited) b) q

end Distribution
namespace Time
open Distribution
variable {j : ℕ} (A : TM j) (x : Qualified A)

def pool := (Finset.range (packet A x).d).filter (late A x)
def allows (C : RawCircuit) (t : ℕ) := Binary.observe C (word A (length A x) t)=true
def reserve (n : ℕ) := Size.width n/64

theorem rangeBound (N : ℕ) (p : ℕ → Prop) :
    ((Finset.range N).filter p).card≤N :=
  (Finset.card_filter_le _ p).trans_eq (Finset.card_range N)

theorem size : (pool A x).card≤2^(2*length A x+2) :=
  (rangeBound (packet A x).d (late A x)).trans_eq (Size.deadline A x)

def stable (s : Finset RawCircuit) :=
  Stable (pool A x) (candidate (packet A x)) tally (allows A x)
    (2*length A x+2) (reserve (length A x)) s

def core (s : Finset RawCircuit) := keep (allows A x) (pool A x) s
def verified (s : Finset RawCircuit) :=
  valid (candidate (packet A x)) s ∧ bill tally s≤reserve (length A x)

theorem fixed_set (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∃ s : Finset RawCircuit, stable A x s := by
  obtain ⟨N,h⟩ := together_late A norm
  refine ⟨N,fun x l => Distribution.choose (by omega) (size A x) ?_⟩
  intro s valid cost
  have cheap : small A x s id := by
    refine ⟨valid,?_⟩
    unfold reserve bill at cost
    change 32*(∑ i∈s, tally i)≤_
    omega
  obtain ⟨t,b,_,p⟩ := h x l _ s id cheap
  exact ⟨t,(member _ _).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.2,b⟩,p⟩⟩

theorem positive (l : 64≤length A x) : 0<reserve (length A x) := by
  have r : 1≤Nat.sqrt (length A x) := Nat.le_sqrt.mpr (by omega)
  have low : length A x≤Size.width (length A x) := Nat.le_mul_of_pos_right _ r
  unfold reserve;omega

/-- The factor is exact in powers of two. For example, when the new
menu costs at most reserve/(2N+2), at least half of this *same* set
survives. The set can be small, and is selected nonuniformly. -/
theorem horizontal (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∃ s : Finset RawCircuit, verified A x s ∧ (core A x s).Nonempty ∧
        (∀ t∈core A x s, late A x t ∧
          ¬ActualTraceInv (machine A).toTM (packet A x).cfg t (Park.header A) (high (verdictAddr j)) ink) ∧
        ∀ r : Finset RawCircuit, verified A x r →
          (keep (allows A x) (core A x s) r).Nonempty ∧
          ∀ k : ℕ, (2*length A x+2)*bill tally r≤k*reserve (length A x) →
            (core A x s).card≤2^k*(keep (allows A x) (core A x s) r).card := by
  obtain ⟨N,g⟩ := fixed_set A norm
  refine ⟨max N 64,fun x l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  have pos := positive A x b
  obtain ⟨s,hs⟩ := g x a
  unfold stable at hs
  refine ⟨s,⟨hs.admissible,hs.charge⟩,hs.inhabited,?_,?_⟩
  · intro t m
    have v := ((member _ _).mp m).1
    exact ⟨(Finset.mem_filter.mp v).2,Truth.absent A x t⟩
  rintro r ⟨v,k⟩
  exact ⟨also hs pos v k,fun _ p => ratio hs pos v k p⟩

end Time
end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.Time.fixed_set
#print axioms CoastlineQ.Own.Time.horizontal
