import ChooseChild
import FixedTests
import FreshFormula

/-! # One common parent point with opposite forced children

Both sets consist of live, nonterminal parents. They are NOT the positive and
negative sets of the original decision problem. No global answer is prescribed
when both children are live or when the parent is already a legal witness.
-/
namespace LiveFork
open Complexity PNP LivePairs OnePoint FixedTests
open PNP.PrefixLanguage (Live Word)
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical

def append (p : Query) (w : Word) : Query := (p.1,p.2 ++ w)
def child (p : Query) (b : Bool) : Query := append p [b]

def Forced (q : Query) (b : Bool) := ¬ Witness q.1 q.2 ∧ ∀ i : Bool, yes (child q i) ↔ i = b

def parents (b : Bool) := {q : Query | Forced q b}

def Switch (z : Point) := z ∈ side (parents false) ∧ z ∈ side (parents true)

theorem positive {p : Query} {b} (h : Forced p b) : yes p := by
  obtain ⟨w,hw,t,et⟩ := (h.2 b).mpr rfl
  exact ⟨w,hw,[b] ++ t,(List.append_assoc p.2 [b] t).symm.trans et⟩

/-- Even on the positive parent, every admissible extension is constrained. -/
theorem all_extensions {p : Query} {b} (h : Forced p b) (w : Word)
    (hw : Witness p.1 w) (e : p.2 <+: w) : p.2 ++ [b] <+: w := by
  obtain ⟨suffix,rfl⟩ := e
  cases suffix with
  | nil => exact (h.1 (by simpa using hw)).elim
  | cons a t =>
    have pref : p.2 ++ [a] <+: p.2 ++ a::t := ⟨t,List.append_assoc _ _ _⟩
    have ab := (h.2 a).mp ⟨_,hw,pref⟩
    exact ab ▸ pref

theorem change (w : Word) (k : ℕ) : ∃ m, ∀ p q : Query, view m p = view m q →
    view k (append p w) = view k (append q w) := by
  apply query_modulus (f:=fun z : Word => z ++ w) (fun p => append p w)
  · exact Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP w)
  · exact fun q => (List.append_assoc (delimit q.1) q.2 w).symm

/-- Reverse inclusion in the machine model, not just a count of table entries. -/
theorem r1_language : ArithmeticTransfer.SourceTransfer ↔ PrefixLanguage.language ∉ P := by
  constructor
  · intro h
    obtain ⟨U,paired⟩ := one_coupling.mp h
    exact (Projection.boundary_iff _).mp ((Projection.boundary_iff_sameProjection _).mpr paired.original)
  · intro no
    apply ArithmeticTransfer.source_iff_no_supply.mpr
    rintro ⟨s⟩
    have eq := s.correct
    have tables := read s.reader.level (fun t => s.reader.decode t = true)
    have canon : FPPred (fun z => z = pair (pairFst z) (pairSnd z)) := by
      have flag := eqFlagFn_mem_FP id_mem_FP (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)
      have hlen : ∀ z, (Cobham.eqFlag z (pair (pairFst z) (pairSnd z))).length ≤ 1 := by
        intro z
        rcases Cobham.eqFlag_flag z (pair (pairFst z) (pairSnd z)) with h|h <;> simp [h]
      exact (FPPred.of_bounded_key flag hlen (fun b => b = [true])).of_iff
        fun z => Cobham.eqFlag_eq_true_iff z _
    apply no
    apply FPPred.mem_P
    refine (canon.and tables).of_iff ?_
    intro z
    constructor
    · rintro ⟨hz,yesTable⟩
      rw [hz] at yesTable
      exact ⟨_,_,hz,(eq _ _).mp yesTable⟩
    · rintro ⟨x,p,rfl,live⟩
      exact ⟨by rw [pairFst_pair,pairSnd_pair],(eq _ _).mpr live⟩

/-- A polynomial-time separator of the two kinds of exclusively live fork
already decides the original variable-length prefix language. -/
theorem of_policy (H : Language) (hp : H ∈ P)
    (policy : ∀ q b, Forced q b → (packed q ∈ H ↔ b = true)) :
    PrefixLanguage.language ∈ P := by
  apply ChooseChild.solves H hp
  intro x p live nonterm
  let q : Query := (x,p)
  let b := decide (pair x p ∈ H)
  change yes (child q b)
  by_contra miss
  have forced : Forced q (!b) := by
    refine ⟨nonterm,?_⟩
    obtain ⟨w,hw,t,ht⟩ := live
    cases t with
    | nil => rw [List.append_nil] at ht; exact (nonterm (ht.symm ▸ hw)).elim
    | cons a t =>
      have hit : yes (child q a) := ⟨w,hw,t,(List.append_assoc p [a] t).trans ht⟩
      have ne : a ≠ b := fun e => miss (e ▸ hit)
      have eq : a = (!b) := (by decide : ∀ u v : Bool, u ≠ v → u = (!v)) a b ne
      intro i
      constructor
      · intro hi
        exact (by decide : ∀ u v : Bool, u ≠ v → u = (!v)) i b (fun e => miss (e ▸ hi))
      · intro ei
        exact (eq.trans ei.symm) ▸ hit
  have self : (b = true ↔ (!b) = true) := by
    exact (decide_eq_true_iff (p:=pair x p ∈ H)).trans (policy q _ forced)
  cases b <;> simp at self

/-- The topological quantifier translation: the single observation point
can be required to have two live representatives with incompatible moves. -/
theorem one_switch : ArithmeticTransfer.SourceTransfer ↔ ∃ z : Point, Switch z := by
  constructor
  · intro r1
    unfold Switch
    by_contra none
    have sep : ∃ k d, Exchange.Separates (parents true) (parents false) k d := by
      by_contra no
      obtain ⟨z,ht,hf⟩ := (Exchange.dichotomy _ _).mpr no
      exact none ⟨z,hf,ht⟩
    obtain ⟨k,d,ht,hf⟩ := sep
    let H := {w : Word | d (TriangleSimulation.signature k w) = true}
    have hp : H ∈ P := FPPred.mem_P (read k (fun r => d r = true))
    apply r1_language.mp r1
    apply of_policy H hp
    intro q b h
    change d (view k q) = true ↔ b = true
    cases b
    · rw [hf q h]
    · rw [ht q h]
  · rintro ⟨z,hf,ht⟩
    apply levels.mpr
    intro k
    obtain ⟨m,go⟩ := change [false] k
    obtain ⟨x,hx,ex⟩ := LimitPoint.recover entry (parents false) hf m
    obtain ⟨y,hy,ey⟩ := LimitPoint.recover entry (parents true) ht m
    have e := (entry_eq m x y).mp (ex.trans ey.symm)
    exact ⟨(child x false,child y false),⟨(hx.2 false).mpr rfl,
      fun bad => Bool.false_ne_true ((hy.2 false).mp bad)⟩,go _ _ e⟩
end LiveFork
