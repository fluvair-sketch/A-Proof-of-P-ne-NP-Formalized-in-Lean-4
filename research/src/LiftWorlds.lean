import LiftCompile

/-! Three positions and all six layouts. For one observation level,
a scene includes all sixty-four yes/no questions and both child
reports. The formula and the balanced physical dimensions are common. -/
namespace Elevator
open Complexity LivePairs LiveFork FixedTests SecondExchange
open BarrierRoundTrip
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

abbrev Door := Fin 3
abbrev World := Door × Bool
abbrev Venue := Fin 3
def room (w : World) (d : Door) : Venue :=
  if d=w.1 then 0 else if (decide (d=w.1+1) ^^ w.2) then 1 else 2
theorem hall (w : World) (d : Door) : room w d=0 ↔ d=w.1 := by
  exact (by decide : ∀ w : World, ∀ d : Door, room w d=0 ↔ d=w.1) _ _

theorem six : (∀ w : World, ∀ a b, room w a=room w b → a=b) ∧
    (∀ u v : World, (∀ d, room u d=room v d) → u=v) := by decide

theorem all_layouts (f : Door → Venue) (inj : ∀ i j, f i=f j → i=j) :
    ∃! w, ∀ d, room w d=f d := by
  obtain ⟨w,p,q,r⟩ := (by decide :
    ∀ a b c : Fin 3, a≠b → a≠c → b≠c →
    ∃ w : World, room w 0=a ∧ room w 1=b ∧ room w 2=c)
    (f 0) (f 1) (f 2) (fun e => (by decide : (0:Door)≠1) (inj _ _ e))
    (fun e => (by decide : (0:Door)≠2) (inj _ _ e))
    (fun e => (by decide : (1:Door)≠2) (inj _ _ e))
  have e (d : Door) : room w d=f d := by
    rcases ((by decide : ∀ d : Door, d=0 ∨ d=1 ∨ d=2) d) with h|h|h
    · exact h.symm ▸ p
    · exact h.symm ▸ q
    · exact h.symm ▸ r
  exact ⟨w,e,fun u good => six.2 _ _ (fun d => (good d).trans (e d).symm)⟩

def serial : World ≃ Fin 6 := Fintype.equivOfCardEq (by simp [World,Door])
def row (w : World) := idx.symm (serial w)
def test (f : World → Bool) : Spec := fun z => f (serial.symm z)
def here (d : Door) := test (fun w => decide (w.1=d))
def orientation := test Prod.snd
theorem named (f : World → Bool) (w : World) : test f (serial w)=f w := by simp [test]
theorem selection (b : Spec) (w : World) : ask b (row w)=b (serial w) := by simp [ask,row]

abbrev Family := World → Spec → Query
structure Scene (k : ℕ) (Q : Family) : Prop where
  truth (w : World) (b : Spec) : Forced (Q w b) (b (serial w))
  geometry (u v : World) (b c : Spec) : EqualReturn.Physical (Q u b) (Q v c)
  agreement (u v : World) (b : Spec) :
    EqualReturn.exposed k (Q u b)=EqualReturn.exposed k (Q v b)

def plan (F : ℕ → SAT.CNF) (q : Query) (A : Panel 5) : Family :=
  fun w b => query F (wire (packed q) (A (row w))) b

def reports (F : ℕ → SAT.CNF) (k : ℕ) (z : W) (b : Spec) :=
  EqualReturn.exposed k (query F z b)

theorem report_bound {F : ℕ → SAT.CNF} (ready : Building F) (k : ℕ) :
    Thread.Absorbed (reports F k) := by
  apply Thread.collect
  intro b
  apply Thread.together
  · exact FixedTests.modulus (ready.fast b) k
  · apply Thread.collect
    intro d
    have right := Cobham.appendFn_mem_FP (ready.fast b) (constFn_mem_FP [d])
    have move : (fun z => packed (child (query F z b) d)) ∈ FP := by
      apply mem_FP_of_eq right
      intro z;exact List.append_assoc _ _ _
    exact FixedTests.modulus move k

theorem lifting {F : ℕ → SAT.CNF} (ready : Building F) (k : ℕ) :
    ∃ j, ∀ q A, Square j q A → Scene k (plan F q A) := by
  obtain ⟨j,all⟩ := report_bound ready k
  refine ⟨j,fun q A sq => ⟨?_,?_,?_⟩⟩
  · intro w b
    rw [← selection b w]
    exact ready.row (sq.1 _).1 (sq.1 _).2 _
  · intro u v b c
    exact physical F (enough (sq.1 _).1) (enough (sq.1 _).1)
      (by rw [wire,wire,pairFst_pair,pairFst_pair]) _ _
  · intro u v b
    exact congrFun (all (wire (packed q) (A (row u)))
      (wire (packed q) (A (row v))) (sq.2.1 _ _)) b

theorem separated (all : ∀ k, ∃ Q, Scene k Q) : P≠NP := by
  intro eq
  have easy : PNP.PrefixLanguage.language ∈ P := eq.symm ▸ PNP.PrefixLanguage.mem_NP
  obtain ⟨k,cap⟩ := (FixedTests.test_iff _).mp easy
  obtain ⟨Q,s⟩ := all k
  let a := Q (0,false) orientation
  let b := Q (0,true) orientation
  have agree : view k (child a false)=view k (child b false) :=
    congrFun (congrArg Prod.snd (s.agreement _ _ _)) false
  have equiv : packed (child a false) ∈ PNP.PrefixLanguage.language ↔
      packed (child b false) ∈ PNP.PrefixLanguage.language :=
    decide_eq_decide.mp (cap.constant_on_types agree)
  have corr (q : Query) : packed q ∈ PNP.PrefixLanguage.language ↔ yes q :=
    mem_pairLang_pair _ _ _
  rw [corr,corr] at equiv
  have w0 := s.truth (0,false) orientation
  have w1 := s.truth (0,true) orientation
  rw [orientation,named] at w0 w1
  exact Bool.false_ne_true ((w1.2 false).mp (equiv.mp ((w0.2 false).mpr rfl)))

end
end Elevator
#print axioms Elevator.six
#print axioms Elevator.lifting
#print axioms Elevator.separated
