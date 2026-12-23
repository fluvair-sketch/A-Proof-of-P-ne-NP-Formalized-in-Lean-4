import OwnEnter
import OwnWindow
import OwnMotionTrace

/-! The checkpoint-to-replay sweep crosses the verdict cell. The
ordinary early reader therefore fixes this cell at its last frame,
while remaining permissive at later times. -/
namespace CoastlineQ.Own.StartBand
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant Quant.Early
open scoped Classical
noncomputable section

variable {P : Packet} {H r : ℕ} {U : Finset Writable}
  {ctrl : ℕ → Meta P.D.toTM.Q} {data : ℕ → Writable → Γ} {z : Cfg 1 P.D.toTM.Q}

private theorem moves (p : ℕ) (d : Dir3) : p ≤ moveIndex p d + 1 := by
  cases d <;> simp [moveIndex] <;> omega

/-- No work head can go from at least r to strictly below r
without reading r at a time strictly before the endpoint. -/
theorem crossed (s : Segment P H U ctrl data) (path : P.D.toTM.reachesIn H P.cfg z)
    (initial : r ≤ (P.cfg.work 0).head) (last : (z.work 0).head < r) :
    Writable.work r ∈ U := by
  by_contra outside
  have lower (t : ℕ) (time : t ≤ H) : r ≤ (ctrl t).workHead := by
    induction t with
    | zero =>
      rw [s.init]
      exact initial
    | succ t ih =>
      have prior := ih (by omega)
      have diff : (ctrl t).workHead ≠ r := by
        intro eq
        have read := (s.heads t time).1
        rw [eq] at read
        exact outside read
      have pos := (Early.follows s (Motion.path path (show t ≤ H by omega)) (j := 0)
        (by omega) rfl s.init s.content).1
      rw [Nat.zero_add] at pos
      have live : (ctrl t).state ≠ P.D.toTM.qhalt := by
        rw [pos]
        exact TM.state_ne_qhalt_of_step (Motion.advance path (show t < H from time))
      rw [(s.step t time live).1]
      dsimp only [nextMeta]
      exact Nat.le_of_succ_le_succ ((show r+1 ≤ (ctrl t).workHead by omega).trans (moves _ _))
  have final := (Early.follows s path (j := 0) (by omega) rfl s.init s.content).1
  rw [Nat.zero_add] at final
  have stuck := lower H le_rfl
  rw [final] at stuck
  exact (Nat.not_lt_of_ge stuck) last

variable {j : ℕ} (A : TM j) (x : Qualified A)

theorem last_head {y : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn (Enter.delay A x) (packet A x).cfg y) :
    (y.work 0).head ≤ 1 := by
  obtain ⟨q,step,hit⟩ := Enter.first A x
  have one : (packedPacketReplayTM A).reachesIn 1 (Enter.beginReplay A x) q :=
    .step step .zero
  rw [TM.reachesIn_right_unique path hit]
  exact (packedPacketReplayTM A).work_head_reachesIn_bound one 0

def threshold (A : TM j) :=
  max (max 16 (2^(machine A).w)) (2*(encodeDesc (machine A)).length+2+verdictAddr j)

theorem first_head (big : threshold A ≤ length A x) :
    verdictAddr j ≤ ((packet A x).cfg.work 0).head := by
  have low := (max_le_iff.mp big).2
  have size : length A x = 2*(encodeDesc (machine A)).length+2+(Shore.total A x.val).length :=
    pair_length _ _
  change verdictAddr j ≤ (Shore.total A x.val).length+1
  omega

def guards (E : RawCircuit) :=
  ∀ y, (machine A).toTM.reachesIn (Enter.delay A x) (packet A x).cfg y →
    ∀ m a v, NativeFits (packet A x).w (Enter.delay A x) m a →
      inv (packet A x) E (Enter.delay A x) m a v = true →
        m = viewMeta y ∧ ∀ i, a i = Writable.work (verdictAddr j) →
          v i = (y.work 0).cells (verdictAddr j)

theorem linear (big : threshold A ≤ length A x) :
    ∃ E : RawCircuit, candidate (packet A x) E ∧ E.length ≤ 640*(length A x+1) ∧
      guards A x E := by
  obtain ⟨large,wide⟩ := max_le_iff.mp (max_le_iff.mp big).1
  have delay := Enter.budget A x
  have grow : 4 ≤ Nat.sqrt (length A x) := Nat.le_sqrt.mpr large
  have affordable : Enter.delay A x ≤ Size.width (length A x) := by
    have scale := Nat.mul_le_mul_left (length A x) grow
    unfold Size.width
    omega
  obtain ⟨U,control,cells,E,s,w,fee,reads⟩ := Bus.window (P := packet A x) (Own.legal A x).2
    (Size.initial A x) (Size.room A x affordable)
  have honest := Early.correct s w (by rw [read_back]; exact reads)
  refine ⟨E,⟨w,(inner _ _).mp honest.2.1⟩,?_,?_⟩
  · have cap : Bus.base (packet A x).D (length A x+1) (Enter.delay A x) ≤
        3*length A x+7 := by
      change max (2^(machine A).w) (length A x+1+Enter.delay A x) ≤ _
      exact max_le (by omega) (by omega)
    unfold Bus.expense at fee
    rw [Size.clock] at fee
    omega
  intro y path m a v fit accept
  have seen := crossed s path (first_head A x big)
    ((last_head A x path).trans_lt (by unfold verdictAddr; omega))
  have exact_end := Early.follows s path (j := 0) (by omega) rfl s.init s.content
  rw [Nat.zero_add] at exact_end
  obtain ⟨same,values⟩ := (reads _ _ _ _ fit).mp accept le_rfl
  refine ⟨same.trans exact_end.1,fun i slot => ?_⟩
  have eq := values i (by rw [slot]; exact seen)
  rw [slot,exact_end.2] at eq
  exact eq

theorem priced (A : TM j) : ∃ K N : ℕ, ∀ x : Qualified A, N ≤ length A x →
    ∃ E : RawCircuit, candidate (packet A x) E ∧ E.length ≤ K*(length A x+1)^2 ∧
      ∀ y, (machine A).toTM.reachesIn (Enter.delay A x) (packet A x).cfg y →
        ∀ m a v, NativeFits (packet A x).w (Enter.delay A x) m a →
          inv (packet A x) E (Enter.delay A x) m a v = true →
            m = viewMeta y ∧ ∀ i, a i = Writable.work (verdictAddr j) →
              v i = (y.work 0).cells (verdictAddr j) := by
  refine ⟨640,threshold A,fun x h => ?_⟩
  obtain ⟨E,ok,size,test⟩ := linear A x h
  exact ⟨E,ok,size.trans (Nat.mul_le_mul_left _
    (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))),test⟩

end
end CoastlineQ.Own.StartBand
#print axioms CoastlineQ.Own.StartBand.crossed
#print axioms CoastlineQ.Own.StartBand.linear
#print axioms CoastlineQ.Own.StartBand.priced
