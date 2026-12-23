import CubeInitWords

/-! An unconditional control. A single fixed bit routes two constant,
fully formed original circuits. Both circuits pass every KEEP row. -/
namespace KnotRoundTrip.Next.Saturation.Byte
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {P : Packet} {j pad w : ℕ} {M : TM j} {r : W}

def lit (b : Bool) : BoolFormula := if b then .tru else .fls
def tiny (b : Bool) := (lit b).compileRaw 1
def side (r : W) := r[0]?.getD false
def route (r : W) := (tiny (!(side r))).encode

theorem size (b : Bool) : (tiny b).encode.length=7 := by cases b <;> rfl
theorem formed (b : Bool) (w : ℕ) :
    (tiny b).WellFormed (width w) ∧
      ∀ x : W, x.length=width w → Binary.observe (tiny b) x=b := by
  have h : Groups.legal (width w) (lit b) := by
    cases b <;> simp [lit,Groups.legal,BoolFormula.vars]
  obtain ⟨wf,_,read⟩ := Raw.render _ _ (by unfold width;omega) h
  have eq : tiny b=(lit b).compileRaw (width w) := by cases b <;> rfl
  rw [eq]
  exact ⟨wf,fun x l => (read _ l).trans (by cases b <;> rfl)⟩

theorem constant (P : Packet) (b : Bool) (t : ℕ) (m : Meta P.D.toTM.Q)
    (a : Addr) (v : Ink) : inv P (tiny b) t m a v=b := (formed b P.w).2 _ (fixed ..)

theorem keep (P : Packet) (b : Bool) (t : ℕ) (m : Meta P.D.toTM.Q)
    (a : Addr) (v : NativeJoin.Old) :
    testTrial P.D.toTM P.cfg P.d (inv P (tiny b)) (.closure t m a v)=true := by
  apply (Stop.transition ..).mpr
  intro _ prior
  have hit := NativeJoin.heads_available prior
  rw [constant] at hit ⊢
  exact hit

theorem tag0 {D : TMDesc} {a : Addr}
    (d : decodeTrialBits (k:=2) w (nativeTrialDecodeState D) r=some (.initial a)) :
    side r=false := by
  have eq := (Aliases.encoded D d).2
  cases r with
  | nil => rfl
  | cons h t => exact (List.cons.inj (show h :: t.take 1=[false,false] from eq)).1

theorem tag1 {D : TMDesc} {t : ℕ} {m : Meta D.toTM.Q} {a : Addr} {v : Ink}
    (d : decodeTrialBits (k:=2) w (nativeTrialDecodeState D) r=some (.forbid t m a v)) :
    side r=true := by
  have h := (Shore.decode D w r).trans d
  obtain ⟨item,e,g⟩ := Option.map_eq_some_iff.mp h
  cases item with
  | initial => contradiction
  | closure => contradiction
  | forbid t' m' a' v' =>
    have eq := ((PNPBlueprint.FixedAlternation.NativeSafety.rawForbidTagOK_exact D w 2 r).mpr
      ⟨t',m',a',v',e⟩).2.1
    cases r with
    | nil => contradiction
    | cons k tail => exact (List.cons.inj (show k :: tail.take 1=[true,false] from eq)).1

theorem serve (M : TM j) (pad : ℕ) (r : W) :
    demand (Shore.page M pad) (route r) r := by
  let P := Select.packet M pad
  apply (Head.test_iff M pad (tiny (!(side r))) r).mpr
  change testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P (tiny (!(side r)))) r=true
  rw [testTrialBits]
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some t =>
    cases t with
    | closure n m a v => exact keep .. 
    | initial a =>
      have h := tag0 (D:=machine M) dec
      simp only [testTrial]
      split
      · rw [constant,h];rfl
      rfl
    | forbid n m a v =>
      have h := tag1 (D:=machine M) dec
      simp only [testTrial]
      split
      · rw [constant,h];rfl
      rfl

theorem fast : route∈FP := by
  have read := FPPred.getBit id_mem_FP (UnaryFn.const 0)
  apply mem_FP_of_eq (read.ite_mem_FP (constFn_mem_FP (tiny false).encode)
    (constFn_mem_FP (tiny true).encode))
  intro s
  change (if side s=true then _ else _) = route s
  unfold route
  cases side s <;> rfl

end
end KnotRoundTrip.Next.Saturation.Byte
