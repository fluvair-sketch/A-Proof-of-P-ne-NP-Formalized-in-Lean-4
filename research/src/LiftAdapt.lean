import LiftSignal

/-! Arbitrary ordinary polynomial preprocessing at the first visit
and after either reply. Only the externally visible finite choices are
recorded. There is no restriction to a given traversal or transcript. -/
namespace Elevator
open Complexity LivePairs LiveFork FixedTests SecondExchange CheckedMenu
open BarrierRoundTrip
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

abbrev Rule := Door × (Venue → Door)
def wins (r : Rule) (w : World) := r.1=w.1 ∨ r.2 (room w r.1)=w.1
def byPhase (t : Bool) : Rule := (0,fun v => if (decide (v=1) ^^ t) then 2 else 1)
theorem phase_ok : ∀ w : World, wins (byPhase w.2) w := by unfold wins;decide
theorem no_rule (r : Rule) : ¬∀ w, wins r w :=
  fun h => hard_all ⟨r.1,r.2,fun w _ => h w⟩

theorem quick_of_read {Y : Type} {f : W → Y} (h : Thread.Absorbed f) : quick f := by
  obtain ⟨k,cap⟩ := h
  intro i
  apply (FixedTests.read k (fun t => ∃ y, signature k y=t ∧ f y=i)).of_iff
  intro z
  exact ⟨fun ⟨y,e,hi⟩ => (cap _ _ e).symm.trans hi,fun hit => ⟨z,rfl,hit⟩⟩

theorem map_quick {Y Z : Type} [Fintype Y] {f : W → Y} (h : quick f) (g : Y → Z) :
    quick (fun z => g (f z)) := by
  obtain ⟨k,p⟩ := absorb h
  exact quick_of_read ⟨k,fun a b eq => congrArg g (p _ _ eq)⟩

theorem quick_rule (s : W → Rule) : quick s ↔
    quick (fun z => (s z).1) ∧ ∀ v : Venue, quick (fun z => (s z).2 v) := by
  constructor
  · intro h;exact ⟨map_quick h Prod.fst,fun v => map_quick h (fun a => a.2 v)⟩
  · rintro ⟨p,q⟩
    exact quick_of_read (Thread.together (absorb p) (Thread.collect fun v => absorb (q v)))

def supplied (F : ℕ → SAT.CNF) (z : W) := packed (query F z orientation)
def TwoOn (T : W → W) :=
  ∃ s : W → Rule, quick s ∧ ∀ z w, promise z w → wins (s (T z)) w

theorem colour_of_eq (eq : P=NP) : ∃ c : W → Bool, quick c ∧
    ∀ q b, Forced q b → c (packed q)=b := by
  let L := PNP.PrefixLanguage.language
  have easy : L∈P := eq.symm ▸ PNP.PrefixLanguage.mem_NP
  let c := fun z => decide (z++[true] ∈ L)
  refine ⟨c,?_,fun q b h => ?_⟩
  · obtain ⟨k,r⟩ := (FixedTests.test_iff _).mp easy
    obtain ⟨m,p⟩ := FixedTests.modulus (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP [true])) k
    exact quick_of_read ⟨m,fun x y e => r.constant_on_types (p x y e)⟩
  · have s : packed q++[true]=packed (child q true) := List.append_assoc _ _ _
    have a : packed (child q true)∈L ↔ yes (child q true) := mem_pairLang_pair _ _ _
    unfold c
    rw [s]
    apply Eq.trans (b:=decide (true=b)) (decide_eq_decide.mpr (a.trans (h.2 true)))
    cases b <;> rfl

theorem orientation_live {F : ℕ → SAT.CNF} (r : Building F)
    {z : W} {w : World} (ok : promise z w) : Forced (query F z orientation) w.2 := by
  have a := r.forced ok.1 (row w) ok.2 orientation
  rw [selection,orientation,named] at a
  exact a

theorem run_if {F : ℕ → SAT.CNF} (r : Building F) (eq : P=NP) : TwoOn (supplied F) := by
  obtain ⟨c,q,h⟩ := colour_of_eq eq
  refine ⟨_,map_quick q byPhase,fun z w ok => ?_⟩
  rw [supplied,h _ _ (orientation_live r ok)]
  exact phase_ok _

theorem combine {f : W → W} (fp : f ∈ FP) (h : TwoOn f) : TwoOn id := by
  obtain ⟨s,q,ok⟩ := h
  exact ⟨fun z => s (f z),fun i => (q i).comp fp,ok⟩

theorem ride_iff : TwoOn id ↔ P=NP := by
  constructor
  · rintro ⟨s,q,h⟩
    by_contra ne
    obtain ⟨F,r⟩ := build
    obtain ⟨A,t⟩ := uniform (m:=5) (by decide)
    obtain ⟨k,p⟩ := absorb q
    obtain ⟨x,a⟩ := (Elevator.exact r t).mpr ne k
    let z := publicWord x (A (root x))
    apply no_rule (s (z (0,false)))
    intro w
    rw [p (z (0,false)) (z w) (a.raw _ _)]
    exact h _ _ (promised a.real w)
  · intro eq
    obtain ⟨F,r⟩ := build
    exact combine (r.fast _) (run_if r eq)

theorem packaged {F : ℕ → SAT.CNF} (r : Building F) : TwoOn (supplied F) ↔ P=NP :=
  ⟨fun h => ride_iff.mp (combine (r.fast _) h),run_if r⟩

end
end Elevator
#print axioms Elevator.quick_rule
#print axioms Elevator.ride_iff
#print axioms Elevator.packaged
