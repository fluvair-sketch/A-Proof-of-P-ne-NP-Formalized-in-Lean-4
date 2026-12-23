import Bridge

/-!
# The same fixed zero vector, not an unspecified pair of points

Read only P bits invariant after two page changes. Record the XOR of the
readings at the two distinguished starts; this operation does not identify
the raw start addresses. No dead query contributes anything but zero. At a
positive query each nonzero coordinate yields a real witness.
-/
namespace ZeroFiber
open PNP LivePairs FixedTests OnePoint Book Observation Invariant
open Filter Topology Complexity
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

structure Sensor where
  bit : Page → Bool
  stable : Stable bit
  computes : ∃ L ∈ P, ∀ p, bit p = true ↔ wire p ∈ L

abbrev Pointed := Sensor → Bool

def output (q : Query) : Pointed := fun z => decide (flags z.bit q)
def blank : Pointed := fun _ => false

theorem get (q : Query) (z : Sensor) (h : output q z = true) :
    ∃ cost ≤ cap q+2, ∃ j < width q, (Bisect.cached true 0 (width q) (cap q+2)).run
      (look (width q) (hit q) (restrictTo z.bit q)) = (j,cost) ∧ Follow.Ext q (word q j) :=
  witness z.stable (of_decide_eq_true h)

theorem dead {q : Query} (no : ¬ yes q) : output q = blank := by
  funext z
  exact decide_eq_false (fun f => no (sound z.stable f))

/-- One fixed level of the source suffices for each component of this map.
No coloring, witness or semantic information is needed to read the starts. -/
theorem visible (z : Sensor) : ∃ k, ∀ p q, view k p = view k q → output p z = output q z := by
  obtain ⟨L,hL,accept⟩ := z.computes
  obtain ⟨i,c⟩ := (test_iff _).mp hL
  obtain ⟨k,eq⟩ := start_level i
  refine ⟨k,fun p q e => ?_⟩
  have atBoth (u : Bool) : z.bit (startAt p u) = z.bit (startAt q u) := by
    apply Bool.eq_iff_iff.mpr
    rw [accept,accept]
    have sig : RawWire.names i (startAt p u) = RawWire.names i (startAt q u) :=
      congrArg (fun t => t.2.2.2) (eq _ _ e u)
    exact decide_eq_decide.mp (c.constant_on_types sig)
  unfold output flags
  rw [atBoth,atBoth]

/-- A single successful program computed on all wires gives a detector
permanently equal to one on all live queries. It need not choose roots. -/
theorem universal (h : RawWire.Uniform) : ∃ z : Sensor, ∀ q, yes q → output q z = true := by
  obtain ⟨L,hL,ok⟩ := h
  let bit (p : Page) := decide (wire p ∈ L)
  have anti : ∀ p a, bit (Book.next a p) ≠ bit p := by
    intro p a eq
    exact iff_not_self ((decide_eq_decide.mp eq).symm.trans (ok p a))
  let z : Sensor := ⟨bit,of_flip anti,L,hL,fun _ => decide_eq_true_iff⟩
  exact ⟨z,fun q l => decide_eq_true ((read_phase anti q).mpr l)⟩

/-- Forward direction only: a source boundary locally kills all two-step
invariants, even though a one-step observation can distinguish the pages. -/
theorem kills {p : Point} (hard : Exceptional p) (z : Sensor) :
    ∃ k, ∀ q : Query, profile q k = p k → output q z = false := by
  obtain ⟨k,ok⟩ := visible z
  obtain ⟨r,hr,e⟩ := LimitPoint.recover entry neg hard.2 k
  exact ⟨k,fun q same => (ok q r ((entry_eq _ _ _).mp (same.trans e.symm))).trans
    (congrFun (dead hr) z)⟩

theorem finite (h : ArithmeticTransfer.SourceTransfer) (s : Finset Sensor) :
    ∃ q, yes q ∧ ∀ z ∈ s, output q z = false := by
  obtain ⟨p,hp⟩ := one_point.mp h
  choose k visibleAt using kills hp
  obtain ⟨q,live,eq⟩ := realize hp.1 (s.sup k)
  exact ⟨q,live,fun z mem => visibleAt z q (eq _ (Finset.le_sup (f:=k) mem))⟩

theorem closure_iff : ArithmeticTransfer.SourceTransfer ↔ blank ∈ closure (output '' pos) := by
  constructor
  · intro h
    choose q live same using finite h
    have conv : Tendsto (fun s => output (q s)) atTop (𝓝 blank) := by
      apply tendsto_pi_nhds.mpr
      intro z
      exact tendsto_nhds_of_eventually_eq ((eventually_finset_mem_atTop z).mono fun i hi => same i z hi)
    exact mem_closure_of_tendsto conv (Eventually.of_forall (fun s => ⟨q s,live s,rfl⟩))
  · intro boundary
    apply Bridge.raw_iff.mpr
    intro color
    obtain ⟨z,all⟩ := universal color
    have ev : Continuous (fun t : Pointed => t z) := continuous_apply z
    have open0 : IsOpen {w : Pointed | w z = false} := (isOpen_discrete ({false} : Set Bool)).preimage ev
    obtain ⟨_,mem,q,hq,rfl⟩ := mem_closure_iff.mp boundary _ open0 rfl
    exact Bool.false_ne_true ((show output q z = false from mem).symm.trans (all _ hq))

/-- A single finite menu is an exact obstruction unless one total
calibration is available. Completeness is for all genuine positive sources. -/
theorem finite_iff : ArithmeticTransfer.SourceTransfer ↔
    ∀ s : Finset Sensor, ∃ q, yes q ∧ ∀ z ∈ s, output q z = false := by
  refine ⟨finite,fun h => Bridge.raw_iff.mpr fun c => ?_⟩
  obtain ⟨z,ok⟩ := universal c
  obtain ⟨q,y,no⟩ := h {z}
  exact Bool.false_ne_true ((no z (Finset.mem_singleton_self z)).symm.trans (ok q y))
end
end ZeroFiber
