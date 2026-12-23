import StackSemantics

/-! Countable covers of the ordinary hierarchy. These are mathematical
lists for diagonalization, not FP enumerators. -/
namespace BarrierRoundTrip.HierarchyList
open Complexity
noncomputable section
open scoped Classical

def covers (C : Set Language) :=
  ∃ code : ℕ → Language, ∀ L ∈ C, ∃ j, code j = L

theorem base : covers P := by
  let code := fun n : ℕ => ((Palette.menu (Nat.unpair n).1)[(Nat.unpair n).2]?).getD ∅
  refine ⟨code,fun L h => ?_⟩
  obtain ⟨k,d,hits⟩ := (FixedTests.test_iff _).mp h
  have eq : Palette.test k d = L := by
    ext x
    change d (PNP.TriangleSimulation.signature k x) = true ↔ x ∈ L
    rw [hits,decide_eq_true_eq]
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp (Palette.covers k d)
  refine ⟨Nat.pair k j,?_⟩
  simp only [code,Nat.unpair_pair,atJ,eq,Option.getD]

def coefficients (p : Polynomial ℕ) := p.support.toList.map (fun i => (i,p.coeff i))
def number (p : Polynomial ℕ) := Encodable.encode (coefficients p)

theorem injective : Function.Injective number := by
  intro p q e
  have same : coefficients p = coefficients q := Encodable.encode_injective e
  have atIndex {f g : Polynomial ℕ} (eq : coefficients f = coefficients g)
      (j : ℕ) (nonzero : f.coeff j ≠ 0) : f.coeff j = g.coeff j := by
    have mem : (j,f.coeff j) ∈ coefficients f :=
      List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (Polynomial.mem_support_iff.mpr nonzero),rfl⟩
    rw [eq] at mem
    obtain ⟨i,_,h⟩ := List.mem_map.mp mem
    have ij : i=j := congrArg Prod.fst h
    subst i
    exact (congrArg Prod.snd h).symm
  apply Polynomial.ext
  intro j
  by_cases a : p.coeff j = 0
  · by_cases b : q.coeff j = 0
    · exact a.trans b.symm
    · exact (atIndex same.symm _ b).symm
  · exact atIndex same _ a

def fromNumber (n : ℕ) := if h : ∃ p, number p = n then h.choose else 0
theorem back (p : Polynomial ℕ) : fromNumber (number p) = p := by
  have h : ∃ q, number q = number p := ⟨p,rfl⟩
  rw [fromNumber,dite_eq_left h]
  exact injective h.choose_spec

theorem level (n : ℕ) : covers (SigmaP n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    obtain ⟨code,all⟩ := ih
    rw [SigmaP_succ,PiP]
    refine ⟨fun j => polyExistsLang (fromNumber (Nat.unpair j).1)
        (code (Nat.unpair j).2)ᶜ, ?_⟩
    rintro L ⟨p,T,h,rfl⟩
    obtain ⟨k,hk⟩ := all Tᶜ h
    exact ⟨Nat.pair (number p) k, by simp only [Nat.unpair_pair,back,hk,compl_compl]⟩

theorem list_ph : covers PH := by
  choose code ok using level
  refine ⟨fun n => code (Nat.unpair n).1 (Nat.unpair n).2,fun L h => ?_⟩
  obtain ⟨k,hk⟩ := mem_PH_iff.mp h
  obtain ⟨j,e⟩ := ok k L hk
  exact ⟨Nat.pair k j,by simp only [Nat.unpair_pair,e]⟩
end
end BarrierRoundTrip.HierarchyList

#print axioms BarrierRoundTrip.HierarchyList.list_ph
