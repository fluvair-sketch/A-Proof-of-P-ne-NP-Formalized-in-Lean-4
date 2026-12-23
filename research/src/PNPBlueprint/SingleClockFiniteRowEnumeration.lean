import PNPBlueprint.SingleClockNativeSafety
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Nat.Bits

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity

def slot {k : Nat} (i : Fin (k+2)) : Fin k ⊕ Bool :=
  if h : i.val < k then .inl ⟨i.val,h⟩ else .inr (decide (i.val = k+1))

theorem rowIndex_slot {k : Nat} (i : Fin (k+2)) : rowIndex (slot i) = i.val := by
  unfold slot
  split
  · rfl
  · next h =>
    by_cases e : i.val = k+1
    · simp [e,rowIndex]
    · have hk : i.val = k := by omega
      simp [e,hk,rowIndex]

def index {k : Nat} (i : Fin k ⊕ Bool) : Fin (k+2) :=
  ⟨rowIndex i,by
    rcases i with i|b
    · exact i.isLt.trans (by omega)
    · cases b <;> simp [rowIndex]⟩

theorem slot_index {k : Nat} (i : Fin k ⊕ Bool) : slot (index i) = i := by
  rcases i with i|b
  · simp [slot,index,rowIndex,i.isLt]
  · cases b <;> simp [slot,index,rowIndex]

/-- Exactly two omitted row positions. Enumerate it by i<j on the
k+2 positions, not by constructing all subsets and then filtering. -/
def omittedPairs (k : Nat) : Finset (Finset (Fin (k+2))) :=
  Finset.univ.powersetCard 2

theorem omittedPairs_count (k : Nat) :
    (omittedPairs k).card = (k+2).choose 2 := by
  simp [omittedPairs,Finset.card_powersetCard]

theorem omittedPairs_card {k : Nat} {O : Finset (Fin (k+2))}
    (h : O ∈ omittedPairs k) : O.card = 2 :=
  (Finset.mem_powersetCard.mp h).2

noncomputable def keepSelector {k : Nat} (O : Finset (Fin (k+2))) (h : O ∈ omittedPairs k) :
    Fin k → Fin k ⊕ Bool :=
  fun i => slot (Oᶜ.orderEmbOfFin (show Oᶜ.card = k by
    rw [Finset.card_compl,omittedPairs_card h,Fintype.card_fin]; omega) i)

theorem keepSelector_mono {k : Nat} (O : Finset (Fin (k+2))) (h : O ∈ omittedPairs k) :
    StrictMono (fun i => rowIndex (keepSelector O h i)) := by
  intro i j hij
  unfold keepSelector
  simp only [rowIndex_slot]
  have hc : Oᶜ.card = k := by rw [Finset.card_compl,omittedPairs_card h,Fintype.card_fin]; omega
  exact (Oᶜ.orderEmbOfFin hc).strictMono hij

private theorem emb_eq {k : Nat} {O S : Finset (Fin (k+2))}
    (h : O = S) (ho : O.card = k) (hs : S.card = k) (i : Fin k) :
    O.orderEmbOfFin ho i = S.orderEmbOfFin hs i := by subst S; rfl

theorem all_mono_selectors_covered {k : Nat} (f : Fin k → Fin k ⊕ Bool)
    (hf : StrictMono (fun i => rowIndex (f i))) :
    ∃ O, ∃ h : O ∈ omittedPairs k, f = keepSelector O h := by
  let g : Fin k → Fin (k+2) := fun i => index (f i)
  have hg : StrictMono g := hf
  let S := Finset.univ.image g
  have hs : S.card = k := by
    simp [S,Finset.card_image_of_injective Finset.univ hg.injective]
  let O := Sᶜ
  have ho : O ∈ omittedPairs k := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _,by simp [O,Finset.card_compl,hs]⟩
  refine ⟨O,ho,?_⟩
  have he : g = S.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) hg
  funext i
  have hcomp : Oᶜ = S := by simp [O]
  unfold keepSelector
  have hii : (Oᶜ.orderEmbOfFin (show Oᶜ.card = k by rw [hcomp]; exact hs) i) =
      S.orderEmbOfFin hs i := by
    exact emb_eq hcomp _ _ i
  rw [hii,← he]
  exact (slot_index (f i)).symm

/-- Semantic equivalence of the bounded quadratic list of omitted pairs to
the old universal monotone-row antecedent (before checking duplicate
physical addresses). -/
theorem omittedPairs_test_equiv {k : Nat} (P : (Fin k → Fin k ⊕ Bool) → Prop) :
    (∀ O (h : O ∈ omittedPairs k), P (keepSelector O h)) ↔
    ∀ f, StrictMono (fun i => rowIndex (f i)) → P f := by
  constructor
  · intro h f hf
    obtain ⟨O,ho,he⟩ := all_mono_selectors_covered f hf
    exact he ▸ h O ho
  · intro h O ho
    exact h _ (keepSelector_mono O ho)

/-- Total exact timed probe: an early halt does not generate a fictitious
continuation. This does not yet assign an actual short TM clock to δ lookup. -/
def probeExact (tm : TM 1) : Nat → Cfg 1 tm.Q → Option (Cfg 1 tm.Q)
  | 0,c => some c
  | t+1,c => (tm.step c).bind (probeExact tm t)

theorem probeExact_iff (tm : TM 1) (t : Nat) (c cf : Cfg 1 tm.Q) :
    probeExact tm t c = some cf ↔ tm.reachesIn t c cf := by
  induction t generalizing c with
  | zero =>
    constructor
    · intro h; have he := Option.some.inj h; subst cf; exact .zero
    · intro h; cases h; rfl
  | succ t ih =>
    constructor
    · intro h
      simp only [probeExact,Option.bind_eq_some_iff] at h
      obtain ⟨c',hs,hr⟩ := h
      exact .step hs ((ih c').mp hr)
    · intro h
      cases h with
      | step hs hr => exact Option.bind_eq_some_iff.mpr ⟨_,hs,(ih _).mpr hr⟩

/-- Exactly the practical antecedent: enumerate only omitted pairs, and
ignore keep selectors with duplicate physical addresses. -/
def EnumeratedAdvance {k : Nat} (tm : TM 1) (I : Nat → Γ)
    (deadline : Nat) (A : LocalInv k tm.Q) : Prop :=
  ∀ t < deadline, ∀ (m : Meta tm.Q) (a : Fin k → Writable)
    (v : Fin k ⊕ Bool → Γ),
    m.state ≠ tm.qhalt → Function.Injective a → Consistent (extendAddr m a) v →
    (∀ O (hh : O ∈ omittedPairs k),
      Function.Injective (fun i => extendAddr m a (keepSelector O hh i)) →
      A t m (fun i => extendAddr m a (keepSelector O hh i))
        (fun i => v (keepSelector O hh i))) →
    A (t+1) (nextMeta tm I m (v (.inr false)) (v (.inr true))) a
      (fun i => nextCell tm I m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i)))

theorem enumeratedAdvance_iff {k : Nat} (tm : TM 1) (I : Nat → Γ) (d : Nat)
    (A : LocalInv k tm.Q) : EnumeratedAdvance tm I d A ↔ LocalAdvance tm I d A := by
  constructor
  · intro h t ht m a v hs ha hv hstep
    apply h t ht m a v hs ha hv
    intro O hm inj
    exact hstep (keepSelector O hm) (keepSelector_mono O hm) inj
  · intro h t ht m a v hs ha hv hstep
    apply h t ht m a v hs ha hv
    intro f hf
    obtain ⟨O,ho,he⟩ := all_mono_selectors_covered f hf
    subst f
    exact hstep O ho

/-- Total, row-finite local closure is exactly as strong as the old
ordered-selector checker on the actual unbounded semantic interface. -/
theorem no_actual_accept_of_enumerated {k : Nat} {tm : TM 1}
    {A : LocalInv k tm.Q} {I : Nat → Γ} {d n : Nat} {c cf : Cfg 1 tm.Q}
    (hk : 0 < k) (hi : c.input.cells = I) (hInit : AllLocal A 0 c)
    (hCheck : EnumeratedAdvance tm I d A) (hSafe : RejectsHaltOne tm d A)
    (hRun : tm.reachesIn n c cf) (hTime : n ≤ d) (hHalt : tm.halted cf) :
    cf.output.cells 1 ≠ Γ.one :=
  no_actual_accept_of_local_safety hk hi hInit
    ((enumeratedAdvance_iff tm I d A).mp hCheck) hSafe hRun hTime hHalt

/-- The executable-style option checker has a unique, actual value on
the exact canonical unpadded probe; no padded run is simulated here. -/
theorem probeExact_raw_on_compiler {j : Nat} (D : TM j) :
    let M := nativePackedCompilerTM D
    let d := encodeDesc M.descOfTM
    probeExact M.descOfTM.toTM (nativePackedPrepCost d.length d.length d.length.bits.length)
      (M.descOfTM.toTM.initCfg d) = some (rawCompilerCheckpoint D []) :=
  (probeExact_iff _ _ _ _).mpr (rawCompiler_zero_probe D)

/- A computationally explicit selector; the verifier can loop p < q in
Fin(k+2) and calculate each retained index directly, without sorting or
building the full powerset. -/
def skipTwoRaw (p q i : Nat) : Nat :=
  if i < p then i else if i+1 < q then i+1 else i+2

private theorem skipTwoRaw_lt (k : Nat) (p q : Fin (k+2)) (i : Fin k) :
    skipTwoRaw p.val q.val i.val < k+2 := by
  have hi := i.isLt
  unfold skipTwoRaw
  split
  · omega
  · split <;> omega

def skipTwo {k : Nat} (p q : Fin (k+2)) (i : Fin k) : Fin (k+2) :=
  ⟨skipTwoRaw p.val q.val i.val,skipTwoRaw_lt k p q i⟩

theorem skipTwo_mono {k : Nat} (p q : Fin (k+2)) :
    StrictMono (skipTwo p q) := by
  intro i j h
  change i.val < j.val at h
  change skipTwoRaw p.val q.val i.val < skipTwoRaw p.val q.val j.val
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val <;>
    by_cases hiq : i.val+1 < q.val <;> by_cases hjq : j.val+1 < q.val <;>
    simp [skipTwoRaw,hi,hj,hiq,hjq] <;> omega

theorem skipTwo_mem_compl {k : Nat} (p q : Fin (k+2)) (hpq : p < q) (i : Fin k) :
    skipTwo p q i ∈ ({p,q} : Finset (Fin (k+2)))ᶜ := by
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
  change p.val < q.val at hpq
  unfold skipTwo skipTwoRaw
  dsimp only
  split <;> (try omega) <;> split <;> omega

theorem skipTwo_eq_keepSelector {k : Nat} (p q : Fin (k+2)) (hpq : p < q)
    (h : ({p,q} : Finset (Fin (k+2))) ∈ omittedPairs k) :
    (fun i => slot (skipTwo p q i)) = keepSelector {p,q} h := by
  have hcard : (({p,q} : Finset (Fin (k+2)))ᶜ).card = k := by
    rw [Finset.card_compl,omittedPairs_card h,Fintype.card_fin]; omega
  have he := Finset.orderEmbOfFin_unique hcard (skipTwo_mem_compl p q hpq) (skipTwo_mono p q)
  funext i
  exact congrArg slot (congrFun he i)

/-- At most (k+2)^2 cheap pair-loop slots, exactly choose(k+2,2)
authoritative tests. This branch loop is directly Boolean and uses no
library powerset or noncomputable increasing-selector construction. -/
def testAllKeep {k : Nat} (P : (Fin k → Fin k ⊕ Bool) → Bool) : Bool :=
  (List.finRange (k+2)).all fun p =>
    (List.finRange (k+2)).all fun q =>
      if p < q then P (fun i => slot (skipTwo p q i)) else true

theorem testAllKeep_iff {k : Nat} (P : (Fin k → Fin k ⊕ Bool) → Bool) :
    testAllKeep P = true ↔
      ∀ O (h : O ∈ omittedPairs k), P (keepSelector O h) = true := by
  constructor
  · intro h O hO
    have hc := omittedPairs_card hO
    obtain ⟨p,q,hne,rfl⟩ := Finset.card_eq_two.mp hc
    by_cases hpq : p < q
    · have he := (List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_finRange p))) q (List.mem_finRange q)
      simpa [hpq,skipTwo_eq_keepSelector p q hpq hO] using he
    · have hqp : q < p := lt_of_le_of_ne (le_of_not_gt hpq) (Ne.symm hne)
      have hOE : ({p,q} : Finset (Fin (k+2))) = {q,p} := Finset.pair_comm _ _
      have hO' : ({q,p} : Finset (Fin (k+2))) ∈ omittedPairs k := hOE ▸ hO
      have he := (List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q))) p (List.mem_finRange p)
      have hs : P (keepSelector {q,p} hO') = true := by
        simpa [hqp,skipTwo_eq_keepSelector q p hqp hO'] using he
      revert hO
      rw [hOE]
      intro _
      exact hs
  · intro h
    apply List.all_eq_true.mpr
    intro p _
    apply List.all_eq_true.mpr
    intro q _
    by_cases hpq : p < q
    · have hO : ({p,q} : Finset (Fin (k+2))) ∈ omittedPairs k := by
        apply Finset.mem_powersetCard.mpr
        exact ⟨Finset.subset_univ _,Finset.card_pair_eq_two_iff.mpr (ne_of_lt hpq)⟩
      simpa [hpq,skipTwo_eq_keepSelector p q hpq hO] using h {p,q} hO
    · simp [hpq]

abbrev BoolInv (k : Nat) (Q : Type) :=
  Nat → Meta Q → (Fin k → Writable) → (Fin k → Γ) → Bool

def asProp {k : Nat} {Q : Type} (A : BoolInv k Q) : LocalInv k Q :=
  fun t m addr val => A t m addr val = true

inductive Trial (k : Nat) (Q : Type) where
  | initial (a : Fin k → Writable)
  | closure (t : Nat) (m : Meta Q) (a : Fin k → Writable)
      (v : Fin k ⊕ Bool → Γ)
  | forbid (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)

def distinctB {k : Nat} (a : Fin k → Writable) : Bool :=
  decide (∀ i j : Fin k, a i = a j → i = j)

def consistentB {k : Nat} (a : Fin k ⊕ Bool → Writable)
    (v : Fin k ⊕ Bool → Γ) : Bool :=
  decide (∀ i j : Fin k ⊕ Bool, a i = a j → v i = v j)

def dangerB {k : Nat} (a : Fin k → Writable) (v : Fin k → Γ) : Bool :=
  decide (∃ i : Fin k, a i = .out 1 ∧ v i = Γ.one)

theorem distinctB_correct {k : Nat} (a : Fin k → Writable) :
    distinctB a = true ↔ Function.Injective a := by simp [distinctB, Function.Injective]

theorem consistentB_correct {k : Nat} (a : Fin k ⊕ Bool → Writable) (v : Fin k ⊕ Bool → Γ) :
    consistentB a v = true ↔ Consistent a v := by
  unfold consistentB Consistent
  exact Iff.of_eq (@decide_eq_true_eq (∀ i j : Fin k ⊕ Bool, a i = a j → v i = v j) _)

theorem dangerB_correct {k : Nat} (a : Fin k → Writable) (v : Fin k → Γ) :
    dangerB a v = true ↔ ∃ i : Fin k, a i = .out 1 ∧ v i = Γ.one := by simp [dangerB]

/-- Total Boolean test of one decoded tagged row. It uses the real
read-only input cells and true native δ, and no noncomputable selector.
For a finite-language implementation all Nat fields can be bounded
before call; no large unary positions need be allocated. -/
def testTrial {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d : Nat)
    (A : BoolInv k tm.Q) (challenge : Trial k tm.Q) : Bool :=
  haveI : DecidableEq tm.Q := tm.decEq
  match challenge with
  | .initial a =>
      if distinctB a then A 0 (viewMeta c) a (fun i => viewCell c (a i)) else true
  | .closure t m a v =>
      let addr := extendAddr m a
      let wr := v (.inr false)
      let or := v (.inr true)
      if t < d ∧ m.state ≠ tm.qhalt ∧ distinctB a ∧ consistentB addr v then
        let all := testAllKeep fun f =>
          let a' := fun i => addr (f i)
          if distinctB a' then A t m a' (fun i => v (f i)) else true
        if all then
          A (t+1) (nextMeta tm c.input.cells m wr or) a
            (fun i => nextCell tm c.input.cells m wr or (a i) (v (.inl i)))
        else true
      else true
  | .forbid t m a v =>
      if t ≤ d ∧ m.state = tm.qhalt ∧ distinctB a ∧ dangerB a v then
        !(A t m a v)
      else true

/-- Passing every typed tagged trial yields the exact alias-safe semantic
invariant. Finite index ranges can later be proved sufficient by actual
head-radius bounds; this statement does not identify those ranges with
the unbounded family automatically. -/
theorem taggedTrial_sound {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d : Nat)
    (A : BoolInv k tm.Q)
    (h : ∀ challenge : Trial k tm.Q, testTrial tm c d A challenge = true) :
    LocalSafeAt k tm d c := by
  refine ⟨asProp A,?_,?_,?_⟩
  · intro a hai
    have hi := (distinctB_correct a).mpr hai
    simpa [testTrial,asProp,hi] using h (.initial a)
  · refine (enumeratedAdvance_iff tm c.input.cells d (asProp A)).mp ?_
    intro t ht m a v hs ha hv hO
    have hdist := (distinctB_correct a).mpr ha
    have halias := (consistentB_correct _ _).mpr hv
    have hall : testAllKeep (fun f =>
        if distinctB (fun i => extendAddr m a (f i)) then
          A t m (fun i => extendAddr m a (f i)) (fun i => v (f i)) else true) = true := by
      apply (testAllKeep_iff _).mpr
      intro O hm
      split
      · next hk => exact hO O hm ((distinctB_correct _).mp hk)
      · rfl
    have hc := h (.closure t m a v)
    simp only [testTrial] at hc
    rw [if_pos (show t < d ∧ m.state ≠ tm.qhalt ∧ distinctB a ∧
      consistentB (extendAddr m a) v from ⟨ht,hs,hdist,halias⟩), if_pos hall] at hc
    exact hc
  · intro t ht m hs a v hai hbad
    have hdist := (distinctB_correct a).mpr hai
    have hb := (dangerB_correct a v).mpr hbad
    have hc := h (.forbid t m a v)
    simp [testTrial,ht,hs,hdist,hb] at hc
    intro ha
    change A t m a v = true at ha
    simp_all

/-- Uniform fixed-width spelling of every trial tag. The 5 scalar fields
are time, state index, and the three heads; addresses use a tape bit and
width position bits; values use precisely two bits each. -/
def trialBitLength (k width : Nat) : Nat :=
  2 + 5*width + k*(width+1) + 2*(k+2)

def readNatField (z : List Bool) (p w : Nat) : Nat :=
  Nat.fromBits ((z.drop p).take w)

private def valueSymbol : Nat → Γ
  | 0 => .zero
  | 1 => .one
  | 2 => .blank
  | _ => .start

def decodeTrialBits {k : Nat} {Q : Type} (width : Nat)
    (decodeState : Nat → Option Q) (z : List Bool) : Option (Trial k Q) := do
  if z.length ≠ trialBitLength k width then none else
  let p := 2+5*width
  let endAddr := p + k*(width+1)
  let a : Fin k → Writable := fun j =>
    let q := p+j.val*(width+1)
    let i := readNatField z (q+1) width
    if z[q]?.getD false then .out i else .work i
  let v : Fin k ⊕ Bool → Γ := fun j => valueSymbol
    (readNatField z (endAddr+2*rowIndex j) 2)
  match readNatField z 0 2 with
  | 0 => some (.initial a)
  | 1 =>
    let qs ← decodeState (readNatField z (2+width) width)
    let m : Meta Q := ⟨qs,readNatField z (2+2*width) width,
      readNatField z (2+3*width) width,readNatField z (2+4*width) width⟩
    some (.closure (readNatField z 2 width) m a v)
  | 2 =>
    let qs ← decodeState (readNatField z (2+width) width)
    let m : Meta Q := ⟨qs,readNatField z (2+2*width) width,
      readNatField z (2+3*width) width,readNatField z (2+4*width) width⟩
    some (.forbid (readNatField z 2 width) m a (fun j => v (.inl j)))
  | _ => none

/-- Actual bit-level tagged evaluator; non-challenges do not veto the
universal test. Circuit evaluation is supplied as a Boolean oracle A;
this definition does not assert a polynomial machine realization. -/
def testTrialBits {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d width : Nat)
    (state : Nat → Option tm.Q) (A : BoolInv k tm.Q) (z : List Bool) : Bool :=
  match decodeTrialBits (k := k) width state z with
  | none => true
  | some test => testTrial tm c d A test

theorem testTrialBits_valid {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d width : Nat)
    (state : Nat → Option tm.Q) (A : BoolInv k tm.Q) (z : List Bool)
    (r : Trial k tm.Q) (h : decodeTrialBits width state z = some r) :
    testTrialBits tm c d width state A z = testTrial tm c d A r := by
  simp [testTrialBits,h]

def addressAtMost (B : Nat) : Writable → Prop
  | .work i | .out i => i ≤ B

def metaAtMost {Q : Type} (B : Nat) (m : Meta Q) : Prop :=
  m.inputHead ≤ B ∧ m.workHead ≤ B ∧ m.outHead ≤ B

def trialAtMost {k : Nat} {Q : Type} (B d : Nat) : Trial k Q → Prop
  | .initial a => ∀ i, addressAtMost (B+d) (a i)
  | .closure t m a _ => t < d ∧ metaAtMost (B+t) m ∧
      ∀ i, addressAtMost (B+d) (a i)
  | .forbid t m a _ => t ≤ d ∧ metaAtMost (B+t) m ∧
      ∀ i, addressAtMost (B+d) (a i)

private theorem moveIndex_le (p : Nat) (s : Dir3) : moveIndex p s ≤ p+1 := by
  cases s <;> simp [moveIndex] <;> omega

private theorem realStep_metaBound {tm : TM 1} {c cf : Cfg 1 tm.Q}
    (hs : tm.step c = some cf) {B : Nat} (hb : metaAtMost B (viewMeta c)) :
    metaAtMost (B+1) (viewMeta cf) := by
  obtain ⟨_,h,_⟩ := exactLocalStep hs rfl
  rw [h]
  rcases hb with ⟨hi,hw,ho⟩
  exact ⟨(moveIndex_le _ _).trans (by omega),
    (moveIndex_le _ _).trans (by omega),(moveIndex_le _ _).trans (by omega)⟩

/-- Finite bounded challenge set suffices for the real trace; head radius is
proved inductively from the actual step, not assumed for abstract rows. -/
theorem boundedTaggedTrial_rejects {k : Nat} (tm : TM 1) (c f : Cfg 1 tm.Q)
    (B d n : Nat) (A : BoolInv k tm.Q)
    (hk : 0 < k) (hkB : k ≤ B+d) (hm : metaAtMost B (viewMeta c))
    (hr : tm.reachesIn n c f) (htime : n ≤ d) (hf : tm.halted f)
    (valid : ∀ x : Trial k tm.Q, trialAtMost B d x → testTrial tm c d A x = true) :
    f.output.cells 1 ≠ Γ.one := by
  let Safe (t : Nat) (q : Cfg 1 tm.Q) :=
    metaAtMost (B+t) (viewMeta q) ∧ q.input.cells = c.input.cells ∧
    ∀ a : Fin k → Writable, (∀ i, addressAtMost (B+d) (a i)) →
      Function.Injective a → A t (viewMeta q) a (fun i => viewCell q (a i)) = true
  have hstep {t : Nat} {p q : Cfg 1 tm.Q}
      (h : tm.step p = some q) (ht : t < d) (hp : Safe t p) : Safe (t+1) q := by
    obtain ⟨hi,hm',hcell⟩ := exactLocalStep h hp.2.1
    refine ⟨by simpa [Nat.add_assoc] using realStep_metaBound h hp.1,hi,?_⟩
    intro a ha hdist
    let row := extendAddr (viewMeta p) a
    let v : Fin k ⊕ Bool → Γ := fun x => viewCell p (row x)
    have hrow (j : Fin k ⊕ Bool) : addressAtMost (B+d) (row j) := by
      rcases j with i|b
      · exact ha i
      · rcases hp.1 with ⟨_,hw,ho⟩
        cases b
        · exact hw.trans (Nat.add_le_add_left (by omega) B)
        · exact ho.trans (Nat.add_le_add_left (by omega) B)
    have hC : Consistent row v := fun i j hij => congrArg (viewCell p) hij
    have hD := (distinctB_correct a).mpr hdist
    have hA := (consistentB_correct _ _).mpr hC
    have hall : testAllKeep (fun g =>
        if distinctB (fun i => row (g i)) then
          A t (viewMeta p) (fun i => row (g i)) (fun i => v (g i)) else true) = true := by
      apply (testAllKeep_iff _).mpr
      intro O ho
      split
      · next hJ => exact hp.2.2 _ (fun i => hrow _) ((distinctB_correct _).mp hJ)
      · rfl
    have hs := tm.state_ne_qhalt_of_step h
    have hcheck := valid (.closure t (viewMeta p) a v) ⟨ht,hp.1,ha⟩
    simp only [testTrial] at hcheck
    rw [if_pos (show t < d ∧ (viewMeta p).state ≠ tm.qhalt ∧ distinctB a ∧ consistentB row v
      from ⟨ht,hs,hD,hA⟩),if_pos hall] at hcheck
    have he : (fun i => viewCell q (a i)) =
        fun i => nextCell tm c.input.cells (viewMeta p) (v (.inr false)) (v (.inr true))
          (a i) (v (.inl i)) := funext (fun i => hcell (a i))
    rw [hm',he]
    exact hcheck
  have hinit : Safe 0 c := by
    refine ⟨by simpa using hm,rfl,?_⟩
    intro a ha hinj
    have hc := valid (.initial a) ha
    simpa [testTrial,(distinctB_correct _).mpr hinj] using hc
  have hprop {p q : Cfg 1 tm.Q} {u : Nat} (hh : tm.reachesIn u p q) :
      ∀ t, t+u ≤ d → Safe t p → Safe (t+u) q := by
    induction hh with
    | zero => intro t _ h; simpa using h
    | @step p mid u q he _ ih =>
      intro t ht h
      have h' := ih (t+1) (by omega) (hstep he (by omega) h)
      rw [show t + (u+1) = (t+1) + u by omega]
      exact h'
  have hs : Safe n f := by simpa using hprop hr 0 (by omega) hinit
  let a : Fin k → Writable := fun i => .out (i.val+1)
  let v : Fin k → Γ := fun i => viewCell f (a i)
  have ha (i : Fin k) : addressAtMost (B+d) (a i) := by
    have hlt := i.isLt
    change i.val+1 ≤ B+d
    omega
  have hinj : Function.Injective a := by
    intro i j e
    apply Fin.ext
    have := Writable.out.inj e
    omega
  intro hbit
  have hD := (distinctB_correct a).mpr hinj
  have hbad := (dangerB_correct a v).mpr ⟨⟨0,hk⟩,rfl,hbit⟩
  have hb := valid (.forbid n (viewMeta f) a v) ⟨htime,hs.1,ha⟩
  have hhalt : (viewMeta f).state = tm.qhalt := hf
  have hT : A n (viewMeta f) a v = true := hs.2.2 a ha hinj
  simp only [testTrial] at hb
  rw [if_pos (show n ≤ d ∧ (viewMeta f).state = tm.qhalt ∧ distinctB a ∧ dangerB a v
    from ⟨htime,hhalt,hD,hbad⟩), hT] at hb
  exact Bool.noConfusion hb

/-- Exactly the remaining serialization condition: every legal bounded
typed trial has a bit spelling. This is distinct from native time cost
and from availability of a small proof circuit. -/
def TrialCodecCovers {k : Nat} {Q : Type} (B d width : Nat)
    (state : Nat → Option Q) : Prop :=
  ∀ r : Trial k Q, trialAtMost B d r → ∃ z,
    z.length = trialBitLength k width ∧ decodeTrialBits width state z = some r

theorem boundedRawTrial_rejects {k : Nat} (tm : TM 1) (c f : Cfg 1 tm.Q)
    (B d n width : Nat) (A : BoolInv k tm.Q) (state : Nat → Option tm.Q)
    (hk : 0 < k) (hkB : k ≤ B+d) (hm : metaAtMost B (viewMeta c))
    (hr : tm.reachesIn n c f) (htime : n ≤ d) (hf : tm.halted f)
    (codec : TrialCodecCovers (k := k) B d width state)
    (valid : ∀ z : List Bool, z.length = trialBitLength k width →
      testTrialBits tm c d width state A z = true) : f.output.cells 1 ≠ Γ.one := by
  apply boundedTaggedTrial_rejects tm c f B d n A hk hkB hm hr htime hf
  intro r hr
  obtain ⟨z,hlen,hdec⟩ := codec r hr
  rw [← testTrialBits_valid _ _ _ _ _ _ _ _ hdec]
  exact valid z hlen

#print axioms boundedRawTrial_rejects
#print axioms boundedTaggedTrial_rejects
#print axioms testTrialBits_valid
#print axioms taggedTrial_sound
#print axioms testAllKeep_iff
#print axioms enumeratedAdvance_iff
#print axioms no_actual_accept_of_enumerated
#print axioms probeExact_raw_on_compiler
#print axioms omittedPairs_count
#print axioms omittedPairs_test_equiv
#print axioms probeExact_iff

private def trialBlocks {α : Type} : (n : Nat) → (Fin n → List α) → List α
  | 0, _ => []
  | n+1, f => f 0 ++ trialBlocks n (fun i => f i.succ)

private theorem trialBlocks_length {α : Type} {n w : Nat} (f : Fin n → List α)
    (h : ∀ i, (f i).length = w) :
    (trialBlocks n f).length = n*w := by
  induction n with
  | zero => simp [trialBlocks]
  | succ n ih =>
    simp [trialBlocks,h,ih (fun i => f i.succ) (fun i => h i.succ),Nat.succ_mul,Nat.add_comm]

private theorem drop_trialBlock {α : Type} {n w : Nat} (f : Fin n → List α)
    (h : ∀ i, (f i).length = w) (i : Fin n) :
    ∃ s, (trialBlocks n f).drop (i.val*w) = f i ++ s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨trialBlocks n (fun i => f i.succ),by simp [trialBlocks]⟩
    · obtain ⟨s,hs⟩ := ih (fun j => f j.succ) (fun j => h j.succ) j
      refine ⟨s,?_⟩
      have hoff : j.succ.val*w = (f 0).length + j.val*w := by simp [h,Nat.succ_mul,Nat.add_comm]
      rw [hoff, ← List.drop_drop]
      simpa only [trialBlocks,List.drop_left] using hs

private theorem drop_with_prefix {α : Type} (xs ys : List α) (p : Nat) :
    (xs ++ ys).drop (xs.length+p) = ys.drop p := by
  rw [← List.drop_drop, List.drop_left]

private theorem drop_trialBlock_at {α : Type} {n w : Nat} (pre post : List α)
    (f : Fin n → List α) (h : ∀ i, (f i).length = w) (i : Fin n) :
    ∃ s, (pre ++ trialBlocks n f ++ post).drop (pre.length+i.val*w) = f i ++ s := by
  obtain ⟨s,hs⟩ := drop_trialBlock f h i
  rw [List.append_assoc, drop_with_prefix]
  rw [List.drop_append_of_le_length (by rw [trialBlocks_length f h]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt i.isLt)), hs,List.append_assoc]
  exact ⟨_,rfl⟩

private theorem take_of_block {α : Type} {z x s : List α} {p w : Nat}
    (h : z.drop p = x ++ s) (hw : x.length = w) : (z.drop p).take w = x := by
  rw [h,List.take_append_of_le_length (by omega),← hw,List.take_length]

private theorem bit_of_address_block {z s : List Bool} {p w n : Nat} {b : Bool}
    (h : z.drop p = (b :: Nat.toBits w n) ++ s) :
    (z[p]?.getD false) = b := by
  have ha := congrArg (fun q : List Bool => q[0]?) h
  have hb : z[p]? = some b := by simpa using ha
  simp [hb]
private def addrNumber : Writable → Nat
  | .work n | .out n => n

private def addrTag : Writable → Bool
  | .work _ => false
  | .out _ => true

private def symbolNumber : Γ → Nat
  | .zero => 0
  | .one => 1
  | .blank => 2
  | .start => 3

private def spellRawTrial {k : Nat} (w tag : Nat) (h : Fin 5 → Nat)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ) : List Bool :=
  Nat.toBits 2 tag ++ trialBlocks 5 (fun i => Nat.toBits w (h i)) ++
    trialBlocks k (fun i => addrTag (a i) :: Nat.toBits w (addrNumber (a i))) ++
    trialBlocks (k+2) (fun i => Nat.toBits 2 (symbolNumber (v (slot i))))

private theorem spellRawTrial_readings {k : Nat} (w tag : Nat) (h : Fin 5 → Nat)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (ht : tag < 4) (hh : ∀ i, h i < 2^w) (ha : ∀ i, addrNumber (a i) < 2^w) :
    let z := spellRawTrial w tag h a v
    z.length = trialBitLength k w ∧ readNatField z 0 2 = tag ∧
    (∀ i : Fin 5, readNatField z (2+i.val*w) w = h i) ∧
    (∀ i : Fin k, (z[2+5*w+i.val*(w+1)]?.getD false) = addrTag (a i) ∧
      readNatField z (2+5*w+i.val*(w+1)+1) w = addrNumber (a i)) ∧
    (∀ i, valueSymbol (readNatField z (2+5*w+k*(w+1)+2*rowIndex i) 2) = v i) := by
  dsimp only
  let t := Nat.toBits 2 tag
  let H : Fin 5 → List Bool := fun i => Nat.toBits w (h i)
  let Ar : Fin k → List Bool := fun i => addrTag (a i) :: Nat.toBits w (addrNumber (a i))
  let V : Fin (k+2) → List Bool := fun i => Nat.toBits 2 (symbolNumber (v (slot i)))
  have lt : t.length = 2 := Nat.length_toBits _ _
  have lh (i : Fin 5) : (H i).length = w := Nat.length_toBits _ _
  have la (i : Fin k) : (Ar i).length = w+1 := by simp [Ar,Nat.length_toBits]
  have lv (i : Fin (k+2)) : (V i).length = 2 := Nat.length_toBits _ _
  have hz : spellRawTrial w tag h a v = t ++ trialBlocks 5 H ++ trialBlocks k Ar ++ trialBlocks (k+2) V := rfl
  simp only [hz]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [List.length_append,lt,trialBlocks_length H lh,trialBlocks_length Ar la,
      trialBlocks_length V lv,trialBitLength]
    omega
  · unfold readNatField
    rw [List.drop_zero,show t ++ trialBlocks 5 H ++ trialBlocks k Ar ++ trialBlocks (k+2) V =
      t ++ (trialBlocks 5 H ++ (trialBlocks k Ar ++ trialBlocks (k+2) V)) by simp [List.append_assoc],
      List.take_append_of_le_length (by omega : 2 ≤ t.length),← lt,List.take_length]
    exact Nat.fromBits_toBits ht
  · intro i
    obtain ⟨s,hs⟩ := drop_trialBlock_at t (trialBlocks k Ar ++ trialBlocks (k+2) V) H lh i
    rw [lt,← List.append_assoc] at hs
    unfold readNatField
    rw [take_of_block hs (lh i)]
    exact Nat.fromBits_toBits (hh i)
  · intro i
    obtain ⟨s,hs⟩ := drop_trialBlock_at (t ++ trialBlocks 5 H) (trialBlocks (k+2) V) Ar la i
    rw [List.length_append,lt,trialBlocks_length H lh] at hs
    refine ⟨bit_of_address_block hs,?_⟩
    unfold readNatField
    rw [← List.drop_drop, hs]
    change Nat.fromBits ((Nat.toBits w (addrNumber (a i)) ++ s).take w) = _
    have he : (Nat.toBits w (addrNumber (a i)) ++ s).take w = Nat.toBits w (addrNumber (a i)) :=
      take_of_block (z := Nat.toBits w (addrNumber (a i)) ++ s) (p := 0) (by rfl) (Nat.length_toBits _ _)
    rw [he]
    exact Nat.fromBits_toBits (ha i)
  · intro i
    obtain ⟨s,hs⟩ := drop_trialBlock_at (t ++ trialBlocks 5 H ++ trialBlocks k Ar) [] V lv (index i)
    rw [List.append_nil,List.length_append,List.length_append,lt,trialBlocks_length H lh,
      trialBlocks_length Ar la] at hs
    change _ = _ at hs
    have hi : (index i).val*2 = 2*rowIndex i := by change rowIndex i * 2 = _; omega
    rw [hi] at hs
    rw [readNatField,take_of_block hs (lv (index i))]
    change valueSymbol (Nat.fromBits (Nat.toBits 2 (symbolNumber (v (slot (index i)))))) = v i
    rw [slot_index,Nat.fromBits_toBits (show symbolNumber (v i) < 2^2 by cases v i <;> decide)]
    cases v i <;> rfl
/-- State labels and all bounded coordinates fit the existing raw ABI.
There is no constraint on the circuit witness or the actual machine clock. -/
theorem trialCodecCovers_of_state_and_width {k B d w : Nat} {Q : Type}
    (state : Nat → Option Q) (encodeState : Q → Nat)
    (hs : ∀ q, state (encodeState q) = some q)
    (hq : ∀ q, encodeState q < 2^w) (hb : B+d < 2^w) :
    TrialCodecCovers (k := k) B d w state := by
  have addrFit (a : Fin k → Writable)
      (h : ∀ i, addressAtMost (B+d) (a i)) (i : Fin k) :
      addrNumber (a i) < 2^w := by
    have hi : addrNumber (a i) ≤ B+d := by
      have hh := h i
      cases he : a i <;> simpa [he,addrNumber,addressAtMost] using hh
    omega
  have decodeParts (tag time : Nat) (m : Meta Q) (a : Fin k → Writable)
      (v : Fin k ⊕ Bool → Γ) (ht : tag < 4) (htime : time ≤ d)
      (hm : metaAtMost (B+time) m) (ha : ∀ i, addressAtMost (B+d) (a i)) :
      ∃ z, z.length = trialBitLength k w ∧ readNatField z 0 2 = tag ∧
        readNatField z 2 w = time ∧ readNatField z (2+w) w = encodeState m.state ∧
        readNatField z (2+2*w) w = m.inputHead ∧ readNatField z (2+3*w) w = m.workHead ∧
        readNatField z (2+4*w) w = m.outHead ∧
        (∀ i : Fin k, (if z[2+5*w+i.val*(w+1)]?.getD false then
           Writable.out (readNatField z (2+5*w+i.val*(w+1)+1) w)
         else Writable.work (readNatField z (2+5*w+i.val*(w+1)+1) w)) = a i) ∧
        (∀ i, valueSymbol (readNatField z (2+5*w+k*(w+1)+2*rowIndex i) 2) = v i) := by
    let f : Fin 5 → Nat := fun i =>
      match i.val with
      | 0 => time
      | 1 => encodeState m.state
      | 2 => m.inputHead
      | 3 => m.workHead
      | _ => m.outHead
    have hf (i : Fin 5) : f i < 2^w := by
      rcases hm with ⟨hi,hw,ho⟩
      unfold f
      split <;> first | exact hq _ | omega
    let z := spellRawTrial w tag f a v
    obtain ⟨hl,htg,hh,har,hv⟩ := spellRawTrial_readings w tag f a v ht hf (addrFit a ha)
    refine ⟨z,hl,htg,?_,?_,?_,?_,?_,?_,hv⟩
    · simpa [f] using hh (0 : Fin 5)
    · simpa [f] using hh (1 : Fin 5)
    · exact hh (2 : Fin 5)
    · exact hh (3 : Fin 5)
    · exact hh (4 : Fin 5)
    · intro i
      rw [(har i).1,(har i).2]
      cases a i <;> rfl
  intro r hr
  cases r with
  | initial a =>
    let z := spellRawTrial w 0 (fun _ => 0) a (fun _ => .blank)
    obtain ⟨hl,ht,_,ha,_⟩ := spellRawTrial_readings w 0 (fun _ => 0) a (fun _ => .blank)
      (by decide) (fun _ => Nat.two_pow_pos _) (addrFit a hr)
    refine ⟨z,hl,?_⟩
    change z.length = _ at hl
    change readNatField z 0 2 = _ at ht
    unfold decodeTrialBits
    rw [if_neg (not_ne_iff.mpr hl)]
    dsimp only
    rw [ht]
    change some (Trial.initial (fun i => if z[2+5*w+i.val*(w+1)]?.getD false then
      Writable.out (readNatField z (2+5*w+i.val*(w+1)+1) w) else
      Writable.work (readNatField z (2+5*w+i.val*(w+1)+1) w))) = _
    apply congrArg (fun b => some (Trial.initial b))
    funext i
    change (if z[2+5*w+i.val*(w+1)]?.getD false then
      Writable.out (readNatField z (2+5*w+i.val*(w+1)+1) w)
      else Writable.work (readNatField z (2+5*w+i.val*(w+1)+1) w)) = a i
    have h1 := (ha i).1
    have h2 := (ha i).2
    change z[2+5*w+i.val*(w+1)]?.getD false = _ at h1
    change readNatField z (2+5*w+i.val*(w+1)+1) w = _ at h2
    rw [h1,h2]
    cases a i <;> rfl
  | closure t m a v =>
    obtain ⟨z,hl,htag,ht,hstate,hi,hw,ho,ha,hv⟩ :=
      decodeParts 1 t m a v (by decide) (Nat.le_of_lt hr.1) hr.2.1 hr.2.2
    refine ⟨z,hl,?_⟩
    unfold decodeTrialBits
    rw [if_neg (not_ne_iff.mpr hl)]
    dsimp only
    rw [htag]
    simp only [hstate,hs,Bind.bind, Option.bind]
    rw [ht,hi,hw,ho,show (⟨m.state,m.inputHead,m.workHead,m.outHead⟩ : Meta Q) = m by cases m; rfl,
      funext ha,funext hv]
  | forbid t m a v =>
    let ext : Fin k ⊕ Bool → Γ := Sum.elim v (fun _ => .blank)
    obtain ⟨z,hl,htag,ht,hstate,hi,hw,ho,ha,hv⟩ :=
      decodeParts 2 t m a ext (by decide) hr.1 hr.2.1 hr.2.2
    refine ⟨z,hl,?_⟩
    unfold decodeTrialBits
    rw [if_neg (not_ne_iff.mpr hl)]
    dsimp only
    rw [htag]
    simp only [hstate,hs,Bind.bind, Option.bind]
    rw [ht,hi,hw,ho,show (⟨m.state,m.inputHead,m.workHead,m.outHead⟩ : Meta Q) = m by cases m; rfl,
      funext ha]
    congr 2
    funext i
    exact hv (.inl i)

theorem boundedRawTrial_rejects_of_state_and_width {k : Nat} (tm : TM 1)
    (c f : Cfg 1 tm.Q) (B d n w : Nat) (A : BoolInv k tm.Q)
    (state : Nat → Option tm.Q) (encodeState : tm.Q → Nat)
    (hs : ∀ q, state (encodeState q) = some q) (hq : ∀ q, encodeState q < 2^w)
    (hb : B+d < 2^w) (hk : 0 < k) (hkB : k ≤ B+d)
    (hm : metaAtMost B (viewMeta c)) (hr : tm.reachesIn n c f) (ht : n ≤ d) (hf : tm.halted f)
    (valid : ∀ z : List Bool, z.length = trialBitLength k w →
      testTrialBits tm c d w state A z = true) : f.output.cells 1 ≠ Γ.one :=
  boundedRawTrial_rejects tm c f B d n w A state hk hkB hm hr ht hf
    (trialCodecCovers_of_state_and_width state encodeState hs hq hb) valid

#print axioms trialCodecCovers_of_state_and_width
#print axioms boundedRawTrial_rejects_of_state_and_width
/-- Stock native descriptor state labels, including the sentinel 2^raw.w. -/
def nativeTrialDecodeState (raw : TMDesc) (j : Nat) : Option raw.toTM.Q :=
  if h : j < 2^raw.w+1 then some (⟨j,h⟩ : Fin (2^raw.w+1)) else none

def nativeTrialWidth (raw : TMDesc) (B d : Nat) : Nat :=
  max (raw.w+1) (B+d).size

theorem nativeTrialCodecCovers {k : Nat} (raw : TMDesc) (B d : Nat) :
    TrialCodecCovers (k := k) B d (nativeTrialWidth raw B d) (nativeTrialDecodeState raw) := by
  refine trialCodecCovers_of_state_and_width _ (fun q : raw.toTM.Q => (show Fin (2^raw.w+1) from q).val) ?_ ?_ ?_
  · intro q
    have h : (show Fin (2^raw.w+1) from q).val < 2^raw.w+1 :=
      (show Fin (2^raw.w+1) from q).isLt
    simp only [nativeTrialDecodeState,dif_pos h]
    apply congrArg (fun q : raw.toTM.Q => some q)
    exact Fin.ext rfl
  · intro q
    have h : (show Fin (2^raw.w+1) from q).val < 2^raw.w+1 :=
      (show Fin (2^raw.w+1) from q).isLt
    have hlt : raw.w < nativeTrialWidth raw B d :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    exact (Nat.le_of_lt_succ h).trans_lt (Nat.pow_lt_pow_right (by decide) hlt)
  · exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Actual native descriptor safety at the canonical finite width; no
representation premise, and no hand-picked state dictionary. -/
theorem nativeBoundedRawTrial_rejects {k : Nat} (raw : TMDesc)
    (c f : Cfg 1 raw.toTM.Q) (B d n : Nat) (A : BoolInv k raw.toTM.Q)
    (hk : 0 < k) (hkB : k ≤ B+d) (hm : metaAtMost B (viewMeta c))
    (hr : raw.toTM.reachesIn n c f) (ht : n ≤ d) (hf : raw.toTM.halted f)
    (valid : ∀ z : List Bool, z.length = trialBitLength k (nativeTrialWidth raw B d) →
      testTrialBits raw.toTM c d (nativeTrialWidth raw B d) (nativeTrialDecodeState raw) A z = true) :
    f.output.cells 1 ≠ Γ.one :=
  boundedRawTrial_rejects raw.toTM c f B d n _ A _ hk hkB hm hr ht hf
    (nativeTrialCodecCovers raw B d) valid

#print axioms nativeTrialCodecCovers
#print axioms nativeBoundedRawTrial_rejects


/-- Exact projections used by a successful raw forbidden-row decode. -/
theorem decodeTrialBits_forbid_fields {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool)
    (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hd : decodeTrialBits w state row = some (.forbid t m a v)) :
    (∀ j : Fin k, a j =
      if row[2+5*w+j.val*(w+1)]?.getD false then
        Writable.out (Nat.fromBits ((row.drop (2+5*w+j.val*(w+1)+1)).take w))
      else Writable.work (Nat.fromBits ((row.drop (2+5*w+j.val*(w+1)+1)).take w))) ∧
    (∀ j : Fin k, v j = Γ.one ↔
      Nat.fromBits ((row.drop (2+5*w+k*(w+1)+2*j.val)).take 2) = 1) := by
  unfold decodeTrialBits at hd
  split at hd
  · simp at hd
  · dsimp only at hd
    split at hd
    all_goals try simp at hd
    all_goals
      cases he : state (readNatField row (2+w) w) <;>
        simp [he,Bind.bind,Option.bind] at hd
    rcases hd with ⟨_,_,ha,hv⟩
    constructor
    · intro j
      have h := congrArg (fun f : Fin k → Writable => f j) ha.symm
      exact h
    · intro j
      have h := congrArg (fun f : Fin k → Γ => f j) hv.symm
      rw [h]
      simp [readNatField,rowIndex]
      generalize Nat.fromBits ((row.drop (2+5*w+k*(w+1)+2*j.val)).take 2) = n
      cases n with
      | zero => simp [valueSymbol]
      | succ n => cases n with
        | zero => simp [valueSymbol]
        | succ n => cases n <;> simp [valueSymbol]

theorem decodeTrialBits_forbid_clock_fields {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool)
    (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hd : decodeTrialBits w state row = some (.forbid t m a v)) :
    t = Nat.fromBits ((row.drop 2).take w) ∧
    state (Nat.fromBits ((row.drop (2+w)).take w)) = some m.state := by
  unfold decodeTrialBits at hd
  split at hd
  · simp at hd
  · dsimp only at hd
    split at hd
    all_goals try simp at hd
    all_goals
      cases he : state (readNatField row (2+w) w) <;>
        simp [he,Bind.bind,Option.bind] at hd
    rcases hd with ⟨hTime,hMeta,_,_⟩
    exact ⟨hTime.symm,he.trans (congrArg (fun m : Meta Q => some m.state) hMeta)⟩

#print axioms decodeTrialBits_forbid_clock_fields
#print axioms decodeTrialBits_forbid_fields

end PNPBlueprint.FixedAlternation.NativeSafety
