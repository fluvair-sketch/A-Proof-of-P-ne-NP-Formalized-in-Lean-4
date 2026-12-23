import StaticNamed
import PinnedStack

/-! Two fixed complete languages for the second level, on real encodings.
The Karp reduction chooses the formula and the address length only. It
does not see the subsequent existential choice or its refutation. -/
namespace BarrierRoundTrip.Static
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange
open TapeCuts (possible)
open scoped Classical
noncomputable section

def Complete (H : Language) := H ∈ SigmaP 2 ∧ ∀ T ∈ SigmaP 2, T ≤ₚ H
def wins (φ : CNF) (m : ℕ) := ∃ a : W, a.length=m ∧ ¬possible φ a

theorem base_pack (φ : CNF) (m : ℕ) : base (pack φ m) = root φ m := by
  rw [pack,base,pairFst_pair]
  rfl

theorem valid_iff (φ : CNF) (m : ℕ) (small : m ≤ φ.encode.length) (even : m%2=0) (a : W) :
    valid (pack φ m) a ↔ a.length=m := by
  constructor
  · intro ok
    have e := congrArg List.length (pair_inj ok.1).2
    simpa only [List.length_replicate] using e
  · rintro rfl
    have g := geometry first φ a even
    rw [valid,base_pack]
    have canon : pair (pairFst (pack φ a.length)) (List.replicate a.length true) =
        pack φ a.length := by rw [pack,pairFst_pair]
    exact ⟨canon,g,always φ a small⟩

/-- The same input for the scalar, the exact square, and the released
problem. Every address has a known positive diagonal and a backup panel. -/
theorem comparison (φ : CNF) (m : ℕ) (small : m ≤ φ.encode.length) (even : m%2=0) :
    (pack φ m ∈ scalar ↔ wins φ m) ∧
    (pack φ m ∈ named ↔ wins φ m) ∧
    pack φ m ∈ released ∧ packed (base (pack φ m)) ∈ Board.language 2 := by
  have free : packed (base (pack φ m)) ∈ Board.language 2 := by
    rw [base_pack,Board.packed_iff]
    let a := List.replicate m false
    have le : a.length = m := List.length_replicate
    exact ⟨other a, (full φ m small even).1 a le |>.2.2.1⟩
  refine ⟨?_,?_,⟨List.replicate m false,
    (valid_iff φ m small even _).mpr List.length_replicate,free⟩,free⟩
  · simp only [scalar,Set.mem_ofPred_eq,valid_iff φ m small even,base_pack,wins]
    refine exists_congr fun a => and_congr_right fun len => ?_
    rw [((full φ m small even).1 a len).2.2.2.2]
    by_cases hit : possible φ a <;> simp [hit]
  · simp only [named,Set.mem_ofPred_eq,valid_iff φ m small even,base_pack,wins]
    exact exists_congr fun a => and_congr_right fun len =>
      ((full φ m small even).1 a len).2.2.2.1

theorem same_formula (T : Language) (h : T ∈ SigmaP 2) :
    ∃ (φ : W → CNF) (m : W → ℕ),
      (fun x => (formula (φ x) (m x)).encode) ∈ FP ∧ UnaryFn m ∧
      (fun x => pack (φ x) (m x)) ∈ FP ∧
      ∀ x, let y := pack (φ x) (m x)
           (x ∈ T ↔ y ∈ scalar) ∧ (x ∈ T ↔ y ∈ named) ∧ y ∈ released ∧
           packed (base y) ∈ Board.language 2 ∧
           ∀ a : W, a.length = m x →
             valid y a ∧ Square 2 (base y) (other a) ∧
             (Square 2 (base y) (main a) ↔ value (base y) a = 1) := by
  obtain ⟨m,φ,hm,hφ,size,ok⟩ := AddressNormal.construct T h
  refine ⟨φ,m,formula_fp hφ hm,hm,pack_fp hφ hm,fun x => ?_⟩
  obtain ⟨_,even,small⟩ := size x
  obtain ⟨s,n,r,f⟩ := comparison (φ x) (m x) small even
  have work : x ∈ T ↔ wins (φ x) (m x) := ok x
  refine ⟨work.trans s.symm,work.trans n.symm,r,f,fun a len => ?_⟩
  obtain ⟨_,_,otherOK,iffA,read⟩ := (full _ _ small even).1 a len
  rw [base_pack,iffA,read]
  refine ⟨(valid_iff _ _ small even _).mpr len,otherOK,?_⟩
  by_cases good : possible (φ x) a <;> simp [good]

theorem both_complete : Complete scalar ∧ Complete named := by
  refine ⟨⟨scalar_upper,fun T h => ?_⟩,⟨named_upper,fun T h => ?_⟩⟩
  · obtain ⟨φ,m,_,_,fp,ok⟩ := same_formula T h
    exact ⟨_,fp,fun x => (ok x).1⟩
  · obtain ⟨φ,m,_,_,fp,ok⟩ := same_formula T h
    exact ⟨_,fp,fun x => (ok x).2.1⟩

theorem collapse_iff {H : Language} (h : Complete H) :
    H ∈ NP ↔ NP = coNP := by
  constructor
  · intro low
    have inc := SigmaP_subset_SigmaP_succ 1
    rw [sigma_one] at inc
    apply CoLevel.sigma_two_iff.mp
    refine Set.Subset.antisymm ?_ inc
    intro T t
    obtain ⟨f,fp,e⟩ := h.2 T t
    rw [show T = f ⁻¹' H from Set.ext e]
    exact mem_NP_preimage fp low
  · intro eq
    rw [← CoLevel.sigma_two_iff.mpr eq]
    exact h.1

theorem decision_iff {H : Language} (h : Complete H) :
    H ∈ P ↔ P = NP := by
  constructor
  · intro easy
    have inc := SigmaP_subset_SigmaP_succ 1
    rw [sigma_one] at inc
    exact (show NPHard H from fun T low => h.2 T (inc low)).P_eq_NP_of_mem_P easy
  · intro eq
    rw [← collapse_levels eq 2]
    exact h.1

theorem any_reduction_iff {H : Language} (h : Complete H) (k : ℕ) :
    (H ≤ₚ Board.language k) ↔ (Board.language k).Nonempty ∧ NP = coNP := by
  rw [← AllLevels.second_hard_iff k]
  exact ⟨fun red T ok => (h.2 T ok).trans red,fun red => red H h.1⟩

end
end BarrierRoundTrip.Static
#print axioms BarrierRoundTrip.Static.comparison
#print axioms BarrierRoundTrip.Static.same_formula
#print axioms BarrierRoundTrip.Static.both_complete
#print axioms BarrierRoundTrip.Static.collapse_iff
#print axioms BarrierRoundTrip.Static.decision_iff
#print axioms BarrierRoundTrip.Static.any_reduction_iff
