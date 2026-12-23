import Adversary
import Palette

/-! # The opposing reader game on the two real positive fork families

No gate budget. Each question may be an arbitrary P predicate of the original
input. On this full class finite adaptive reading collapses to one predicate.
The dictionary can answer every finite challenge without changing the past.
-/
namespace InfiniteGame
open PNP LivePairs LiveFork FixedTests Complexity Adversary
open scoped Classical
noncomputable section

abbrev Site := {u : Query × Bool // Forced u.1 u.2}
def target (x : Site) := x.val.2
def source (x : Site) := packed x.val.1

def tests : Set (Site → Bool) := {g | ∃ L ∈ P, ∀ x, (source x ∈ L ↔ g x = true)}

theorem closed : TreeClosed Site tests := by
  intro q
  induction q with
  | leaf b =>
    have c : { _w : List Bool | b = true} ∈ P := FPPred.mem_P (FPPred.const (b = true))
    exact ⟨_,c,fun _ => Iff.rfl⟩
  | ask t left right hl hr =>
    obtain ⟨L,pl,el⟩ := hl
    obtain ⟨R,pr,er⟩ := hr
    obtain ⟨Q,pq,eq⟩ := t.property
    have a : FPPred (fun w => w ∈ Q) := exists_decisionFn_of_mem_P pq
    have b : FPPred (fun w => w ∈ L) := exists_decisionFn_of_mem_P pl
    have c : FPPred (fun w => w ∈ R) := exists_decisionFn_of_mem_P pr
    have work : {w | (w ∈ Q ∧ w ∈ L) ∨ (w ∉ Q ∧ w ∈ R)} ∈ P :=
      FPPred.mem_P ((a.and b).or (a.not.and c))
    refine ⟨_,work,fun x => ?_⟩
    simp only [Set.mem_ofPred_eq,eq,el,er,Tree.eval]
    cases t.val x <;> simp

theorem policy_iff : target ∈ tests ↔ PrefixLanguage.language ∈ P := by
  constructor
  · rintro ⟨H,hp,policy⟩
    exact of_policy H hp (fun q b h => policy ⟨(q,b),h⟩)
  · intro hp
    have read := mem_P_preimage (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP [true])) hp
    refine ⟨_,read,?_⟩
    rintro ⟨⟨q,b⟩,f⟩
    change pair q.1 q.2 ++ [true] ∈ pairLang PrefixLanguage.Live ↔ b = true
    rw [show pair q.1 q.2 ++ [true] = pair q.1 (q.2 ++ [true]) from List.append_assoc _ _ _,
      mem_pairLang_pair]
    exact (f.2 true).trans eq_comm

theorem mixed : Mixed Site target tests ↔ ArithmeticTransfer.SourceTransfer := by
  rw [mixed_iff_not_mem Site target tests closed,policy_iff,r1_language]

theorem dynamic : ArithmeticTransfer.SourceTransfer ↔
    ∃ d : ↥tests → Bool, ∀ (C : ℕ → List (↥tests × Bool) → Option ↥tests) (n : ℕ),
      ∃ x y : Site, target x = true ∧ target y = false ∧
      ∀ t : ↥tests, t ∈ asked d C n → t.val x = d t ∧ t.val y = d t :=
  mixed.symm.trans (mixed_iff_adaptive _ _ _)

theorem tree : ArithmeticTransfer.SourceTransfer ↔
    ∀ q : Adversary.Tree tests, ∃ x : Site, q.eval x ≠ target x :=
  mixed.symm.trans (mixed_iff_no_tree _ _ _)

/-- For the full P alphabet a finite adaptive strategy has no advantage
over a single test. This need not hold on a restricted catalogue. -/
theorem one_or_unbounded : (∃ t ∈ tests, ∀ x : Site, t x = target x) ∨ Loom Site target tests := by
  by_cases h : target ∈ tests
  · exact .inl ⟨_,h,fun _ => rfl⟩
  · exact .inr ((mixed_iff_loom _ _ _).mp ((mixed_iff_not_mem _ _ _ closed).mpr h))
end
end InfiniteGame
