import Complexitylib.Models.TuringMachine.UTM.Internal.Desc
import Complexitylib.Models.TuringMachine.Internal
import Complexitylib.Circuits.Encoding.Formula
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Nat.Bits

/-! Kernel recheck of relevant definitions and trace lemmas from
the PNPBlueprint development.
This module does not import the foreign project's diagonal conclusion. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode

/- Source: SingleClockNativeSafety.lean, lines 7–116
   Original bodies, local namespace. -/
inductive Writable where
  | work (i : Nat)
  | out (i : Nat)
  deriving DecidableEq

structure Meta (Q : Type) where
  state : Q
  inputHead : Nat
  workHead : Nat
  outHead : Nat

def viewMeta {Q : Type} (c : Cfg 1 Q) : Meta Q :=
  ⟨c.state,c.input.head,(c.work 0).head,c.output.head⟩

def viewCell {Q : Type} (c : Cfg 1 Q) : Writable → Γ
  | .work i => (c.work 0).cells i
  | .out i => c.output.cells i

def extendAddr {k : Nat} {Q : Type} (m : Meta Q)
    (a : Fin k → Writable) : Fin k ⊕ Bool → Writable
  | .inl j => a j
  | .inr false => .work m.workHead
  | .inr true => .out m.outHead

def rowIndex {k : Nat} : Fin k ⊕ Bool → Nat
  | .inl i => i.val
  | .inr false => k
  | .inr true => k+1

def Consistent {J : Type} (a : J → Writable) (v : J → Γ) : Prop :=
  ∀ i j, a i = a j → v i = v j

def moveIndex (p : Nat) : Dir3 → Nat
  | .left => p-1
  | .right => p+1
  | .stay => p

theorem moveIndex_head (t : Tape) (d : Dir3) : (t.move d).head = moveIndex t.head d := by
  cases d <;> rfl

abbrev LocalInv (k : Nat) (Q : Type) :=
  Nat → Meta Q → (Fin k → Writable) → (Fin k → Γ) → Prop

def nextMeta (tm : TM 1) (I : Nat → Γ) (m : Meta tm.Q) (wr or : Γ) : Meta tm.Q :=
  let a := tm.δ m.state (I m.inputHead) (fun _ => wr) or
  ⟨a.1,moveIndex m.inputHead a.2.2.2.1,
     moveIndex m.workHead (a.2.2.2.2.1 0),moveIndex m.outHead a.2.2.2.2.2⟩

def nextCell (tm : TM 1) (I : Nat → Γ) (m : Meta tm.Q) (wr or : Γ)
    (a : Writable) (old : Γ) : Γ :=
  let s := tm.δ m.state (I m.inputHead) (fun _ => wr) or
  match a with
  | .work i => if m.workHead ≠ 0 ∧ i = m.workHead then (s.2.1 0).toΓ else old
  | .out i => if m.outHead ≠ 0 ∧ i = m.outHead then s.2.2.1.toΓ else old

def AllLocal {k : Nat} {Q : Type} (A : LocalInv k Q) (t : Nat) (c : Cfg 1 Q) : Prop :=
  ∀ a : Fin k → Writable, Function.Injective a → A t (viewMeta c) a (fun j => viewCell c (a j))

/-- Local closure only gets an arity-k target and the two actual writable
reads. Repeated physical addresses must carry the same symbol. The antecedent
tests only distinct, ordered k-subsets of the extended row; it never quantifies extra tape
contents. A finite checker may bound positions separately. -/
def LocalAdvance {k : Nat} (tm : TM 1) (I : Nat → Γ)
    (deadline : Nat) (A : LocalInv k tm.Q) : Prop :=
  ∀ t < deadline, ∀ (m : Meta tm.Q) (a : Fin k → Writable)
    (v : Fin k ⊕ Bool → Γ),
    m.state ≠ tm.qhalt → Function.Injective a → Consistent (extendAddr m a) v →
    (∀ j : Fin k → Fin k ⊕ Bool,
      StrictMono (fun i => rowIndex (j i)) →
      Function.Injective (fun i => extendAddr m a (j i)) →
      A t m (fun i => extendAddr m a (j i)) (fun i => v (j i))) →
    A (t+1) (nextMeta tm I m (v (.inr false)) (v (.inr true))) a
      (fun i => nextCell tm I m (v (.inr false)) (v (.inr true)) (a i) (v (.inl i)))

/-- Forbid any admitted distinct tuple containing output cell 1 with
value one at a genuine halted state. -/
def RejectsHaltOne {k : Nat} (tm : TM 1) (deadline : Nat)
    (A : LocalInv k tm.Q) : Prop :=
  ∀ t ≤ deadline, ∀ (m : Meta tm.Q), m.state = tm.qhalt →
    ∀ (a : Fin k → Writable) (v : Fin k → Γ),
    Function.Injective a → (∃ i, a i = .out 1 ∧ v i = Γ.one) → ¬ A t m a v

private theorem tape_after (t : Tape) (s : Γ) (d : Dir3) (i : Nat) :
    (t.writeAndMove s d).cells i =
      if t.head ≠ 0 ∧ i = t.head then s else t.cells i := by
  by_cases h : t.head = 0 <;>
    simp [Tape.writeAndMove,Tape.move_cells,Tape.write,h,Function.update_apply]

/-- Exact decomposed update of one true native machine step. -/
theorem exactLocalStep {tm : TM 1} {c cf : Cfg 1 tm.Q} {I : Nat → Γ}
    (hn : tm.step c = some cf) (hi : c.input.cells = I) :
    cf.input.cells = I ∧
    viewMeta cf = nextMeta tm I (viewMeta c) (viewCell c (.work (c.work 0).head))
      (viewCell c (.out c.output.head)) ∧
    ∀ a, viewCell cf a = nextCell tm I (viewMeta c)
      (viewCell c (.work (c.work 0).head)) (viewCell c (.out c.output.head)) a (viewCell c a) := by
  have hnh := tm.state_ne_qhalt_of_step hn
  rw [TM.step, if_neg hnh] at hn
  have he := Option.some.inj hn
  rw [← he]
  have hw : (fun i : Fin 1 => (c.work i).read) = (fun _ => (c.work 0).read) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  have hw' : (fun i : Fin 1 => (c.work i).cells (c.work i).head) =
      (fun _ => (c.work 0).cells (c.work 0).head) := hw
  subst I
  refine ⟨Tape.move_cells _ _,?_,?_⟩
  · simp [viewMeta,viewCell,nextMeta,hw',Tape.read,moveIndex_head,Tape.writeAndMove,Tape.write_head]
  · intro a
    cases a <;>
      simp only [viewMeta,viewCell,nextCell,Tape.read,hw',tape_after] <;> rfl

/- Source: SingleClockFiniteRowEnumeration.lean, lines 10–122
   Original bodies, local namespace. -/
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

/- Source: SingleClockFiniteRowEnumeration.lean, lines 172–314
   Original bodies, local namespace. -/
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

/- Source: SingleClockFiniteRowEnumeration.lean, lines 354–413
   Original bodies, local namespace. -/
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

end KnotRoundTrip.Next.Coast.Native
