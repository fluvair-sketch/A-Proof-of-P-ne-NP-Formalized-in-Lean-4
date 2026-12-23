import CWeight

/-! Uniform upper bound with one two-state observation. The gate
pays for all possibly maximal payloads, without looking at x. The
numerical bound is on the actual Plain.price, not a time bound. -/
namespace KnotRoundTrip.Next.Shape
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shores (payload span)
open Thread (Public Built)
open PNP.TriangleSimulation (Probe)
open scoped Classical
noncomputable section

theorem measure_fp : UnaryFn measure := by
  have z : FPPred (fun a => Assignment.get (pairFst a) (pairSnd a).length=false) :=
    (FPPred.getBit pairFst_mem_FP UnaryFn.index).not.of_iff (fun _ =>
      (by decide : ∀ u : Bool, ¬u=true ↔ u=false) _)
  have t := UnaryFn.ite z ((UnaryFn.const 2).mul (UnaryFn.index.add (UnaryFn.const 1))) (UnaryFn.const 0)
  apply ((UnaryFn.length id_mem_FP).sum t).of_eq
  intro w
  simp only [id_eq,pairFst_pair,pairSnd_pair,List.length_replicate,measure,zeros,
    Finset.sum_filter,cost]

theorem payload_fp : payload ∈ FP := mem_FP_comp (drop_mem_FP id_mem_FP (UnaryFn.const 1))
  pairFst_mem_FP

theorem double_fp : SAT.doubleBits ∈ FP := by
  have full := mem_FP_pair id_mem_FP (constFn_mem_FP [])
  have take := take_mem_FP full ((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP))
  apply mem_FP_of_eq take
  intro w
  change (pair w []).take (2*w.length)=_
  have e : pair w []=SAT.doubleBits w++[false,true] := by simp [pair,delimit,SAT.doubleBits]
  rw [e,← SAT.doubleBits_length]
  exact List.take_left

theorem rebuild :
    (fun a : W => encode a.length (payload a)) ∈ FP := by
  have n := (UnaryFn.length id_mem_FP).sub
    (((UnaryFn.const 2).mul (UnaryFn.length payload_fp)).add (UnaryFn.const 3))
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (Cobham.appendFn_mem_FP (mem_FP_comp payload_fp double_fp)
      (Cobham.appendFn_mem_FP (constFn_mem_FP [true,false]) (n.replicate_mem_FP true)))

theorem flag_fp : FPPred flagged := by
  have s := (UnaryFn.length id_mem_FP).replicate_mem_FP false
  have cond := FPPred.le (measure_fp.comp payload_fp) (UnaryFn.length id_mem_FP)
  exact (Board.eq_fp id_mem_FP s).or ((Board.eq_fp id_mem_FP rebuild).and cond)

theorem gate_public : Public gate :=
  (flag_fp.comp pairSnd_mem_FP).of_iff fun _ => decide_eq_true_iff.symm

def sensor : Probe := ⟨1,2,⟨fun a b => a+b,fun s => if s=1 then 1 else 0⟩⟩
def column (a : W) := if flagged a then [true] else [false]

theorem column_fp : column∈FP := flag_fp.ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)

theorem observes (x a : W) :
    sensor.answer (pair [] (column a))=if gate x a then 1 else 0 := by
  have test : sensor.answer (pair [] [true])=1 ∧ sensor.answer (pair [] [false])=0 := by
    decide +kernel
  by_cases e : flagged a <;> simp [column,gate,e,test.1,test.2]

theorem allowed :
    let p := fun _ : Unit => sensor
    (∀ j, Compare.Eligible (p j)) ∧ (fun _ : W => ([]:W)) ∈ FP ∧ column∈FP ∧
    ∀ x, Cost.respects p (fun _ => []) column x (gate x) := by
  refine ⟨fun _ => ⟨Nat.one_pos,Or.inl (le_refl 2)⟩,constFn_mem_FP _,column_fp,
    fun x a _ b _ h => ?_⟩
  have e : sensor.answer (pair [] (column a))=sensor.answer (pair [] (column b)) := h ()
  rw [observes x,observes x] at e
  cases s : gate x a <;> cases t : gate x b <;> rw [s,t] at e <;> first | rfl | contradiction

theorem short {x y : W} (b : Built x y) {m : ℕ} (p : 0<m) (big : span x≤m^2) :
    Plain.price x y (gate x) ≤ 3+2^(6*m+1) := by
  have a : span x+1 ≤ 2^(2*m) := by
    have t : m+1 ≤ 2^m := Nat.lt_two_pow_self
    rw [mul_comm,pow_mul]
    exact (show span x+1 ≤ (m+1)^2 from by nlinarith).trans (Nat.pow_le_pow_left t _)
  apply (upper b p big).trans
  rw [show 6*m+1=1+2*m+4*m by omega,pow_add,pow_add,pow_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) _

theorem scales {x y : W} (b : Built x y) {r : ℕ} (p : 0<r)
    (l : x.length=Wide.L (2*(r*r))) :
    Plain.price x y (gate x) ≤ 3+2^(162*(r*r)+1) := by
  have m := Nat.mul_pos p p
  have e : span x ≤ (27*(r*r))^2 := by
    rw [span,l,Wide.L,VerifierLift.Public.size]
    have t : 1≤r*r := m
    nlinarith [Nat.mul_le_mul_right (r*r) t]
  exact (short b (by omega) e).trans_eq (by rw [← Nat.mul_assoc 6 27])

end
end KnotRoundTrip.Next.Shape
