import OwnCubeKernel

/-! On eight isolated active closure times, one original circuit
realizes any requested pattern. All old reads are accepted, even
those of distinct selectors of the same row. Only the successor
clock is tested, so clipping of the other fields is harmless. -/
namespace CoastlineQ.Own.Cube.Paint
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits Meta Addr Ink width query)
open Quant Quant.Early
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

private def switch (w k : ℕ) (b : Bool) :=
  if b then BoolFormula.tru else BoolFormula.neg (Words.exactWord 0 (Nat.toBits w k))

private theorem one (P : Packet) (k : ℕ) (b : Bool) (fit : k < 2^P.w) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length ≤ 6*P.w+4 ∧
      ∀ t (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink), t < 2^P.w →
        (inv P C t m a v = true ↔ (t = k → b = true)) := by
  have shape : Groups.legal (width P.w) (switch P.w k b) := by
    intro i hi
    cases b
    · have bound := Words.exact_shape
        (show i ∈ (Words.exactWord 0 (Nat.toBits P.w k)).vars from hi)
      rw [Nat.length_toBits] at bound
      unfold width
      omega
    simp [switch,BoolFormula.vars] at hi
  obtain ⟨wf,size,read⟩ := Raw.render _ _ (by unfold width; omega) shape
  refine ⟨_,wf,?_,?_⟩
  · have cost := Words.exact_cost 0 (Nat.toBits P.w k)
    rw [Nat.length_toBits] at cost
    rw [size]
    cases b <;> simp only [switch,Bool.false_eq_true,ite_false,ite_true,BoolFormula.size] <;> omega
  intro t m a v short
  change Binary.observe _ (query P.D P.w t m a v) = true ↔ _
  rw [read _ (Coast.Native.fixed _ _ _)]
  have eq : (Words.exactWord 0 (Nat.toBits P.w k)).eval
      (Coast.Table.atBit (query P.D P.w t m a v)) = true ↔ t = k := by
    let tail := Nat.toBits P.w m.state.val ++ Nat.toBits P.w m.inputHead ++
      Nat.toBits P.w m.workHead ++ Nat.toBits P.w m.outHead ++
      (Coast.Native.keepAddressBits P.w (a 0) ++ Coast.Native.keepAddressBits P.w (a 1)) ++
      (Coast.Native.initialValueBits (v 0) ++ Coast.Native.initialValueBits (v 1))
    refine (Words.field [] (Nat.toBits P.w t) tail ?_ rfl
      (by rw [Nat.length_toBits,Nat.length_toBits])).trans ?_
    · simp only [Coast.Native.format,Coast.Native.typedInvHeader,tail,List.nil_append,List.append_assoc]
    exact ⟨Coast.Native.faithful short fit,fun h => by rw [h]⟩
  cases b
  · simp only [switch,Bool.false_eq_true,ite_false,BoolFormula.eval]
    exact ⟨fun hit same => by rw [eq.mpr same] at hit; contradiction,
      fun miss => by rw [Bool.eq_false_iff.mpr (mt eq.mp miss)]; rfl⟩
  simp [switch,BoolFormula.eval]

private theorem table (P : Packet) (time : Corner → ℕ) (g : Corner → Bool)
    (fits : ∀ i, time i + 1 < 2^P.w) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length ≤ 48*P.w+41 ∧
      ∀ t (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink), t < 2^P.w →
        (inv P C t m a v = true ↔ ∀ i, t = time i + 1 → g i = true) := by
  choose codes formed cost test using fun i => one P (time i + 1) (g i) (fits i)
  obtain ⟨C,wf,bill,all⟩ := Raw.many (w := width P.w) (b := 6*P.w+4)
    (by unfold width; omega) Finset.univ codes (fun i _ => ⟨formed i,cost i⟩)
  refine ⟨C,wf,?_,fun t m a v small => ?_⟩
  · have eight : (Finset.univ : Finset Corner).card = 8 := by simp [Corner]
    rw [eight] at bill
    omega
  refine (all _ (Coast.Native.fixed (raw := P.D) (w := P.w) (t := t) m a v)).trans ?_
  exact ⟨fun h i => (test i t m a v small).mp (h i (Finset.mem_univ _)),
    fun h i _ => (test i t m a v small).mpr (h i)⟩

variable {j : ℕ} (A : TM j) (x : Qualified A) (row : Corner → Bits) (time : Corner → ℕ)

theorem realize
    (active : ∀ i, ∃ m a v, Coast.Native.decodeTrialBits (k := 2) (packet A x).w
      (packet A x).state (row i) = some (.closure (time i) m a v) ∧
      Staged.active (packet A x) (time i) m a v)
    (inj : Function.Injective time) (apart : ∀ i k, time i ≠ time k + 1)
    (large : ample 1 0 ≤ length A x) (g : Corner → Bool) :
    ∃ C : RawCircuit, C.WellFormed (width (packet A x).w) ∧ C.encode.length ≤ (length A x)^3 ∧
      ∀ i, (Feedback.Native.demand ((family A).packet x) C.encode (row i) ↔ g i = true) := by
  let P := packet A x
  have fits (i : Corner) : time i + 1 < 2^P.w := by
    obtain ⟨_,_,_,_,step⟩ := active i
    exact lt_of_le_of_lt step.1 ((Nat.le_add_left _ _).trans_lt (Size.spare A x))
  obtain ⟨C,wf,fee,read⟩ := table P time g fits
  refine ⟨C,wf,?_,fun i => ?_⟩
  · have bill := raw_charge (m := 0) (Size.clock A x) large (by simp) wf
      (by change C.length ≤ 0+0*(P.w+1)+64*(P.w+1)+5; omega)
    simpa using bill
  obtain ⟨m,a,v,dec,step⟩ := active i
  have prev : NativeJoin.prior (inv P C) (time i) m a v = true := by
    apply (Coast.Native.testAllKeep_iff _).mpr
    intro O _
    dsimp only
    split
    · exact (read _ _ _ _ (Nat.lt_of_succ_lt (fits i))).mpr
        (fun k eq => (apart i k eq).elim)
    rfl
  have next := read _ (Staged.after P m v) a (Staged.contents P m a v) (fits i)
  have valid : (family A).packet x ∈ Shore.dom := NativeSafety.uniformCompactDomain_own A x.val
  unfold Feedback.Native.demand
  rw [Shore.applies,and_iff_right valid,Slice.worker]
  change Coast.Native.testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) (row i) = true ↔ _
  rw [Coast.Native.testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition]
  constructor
  · exact fun h => (next.mp (h step prev)) i rfl
  intro bit _ _
  apply next.mpr
  intro k equal
  rw [← inj (Nat.succ.inj equal)]
  exact bit

end
end CoastlineQ.Own.Cube.Paint
#print axioms CoastlineQ.Own.Cube.Paint.realize
