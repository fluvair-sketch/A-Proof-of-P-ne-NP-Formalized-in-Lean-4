import OwnCubeRefundMachine

/-! Conservation law for the two-register loop. It needs only the
one observed linear combination, not the restoration of the whole
bank. It holds for arbitrary internal products and arbitrary credits.
The last theorem allows the original aggregate G and L errors. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {E q d : ℕ}
namespace Bank
variable (a : Bank E)

def exposed := a.seed+a.seed-a.code

theorem balance (T W C : Square E) :
    exposed (Bank.mk (W-halves C) (W+W-T))=T-C := by
  have pair : halves C+halves C=C := by
    rw [halves,←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  change (W-halves C)+(W-halves C)-(W+W-T)=T-C
  calc
    _ = T-(halves C+halves C) := by abel
    _ = T-C := by rw [pair]

theorem recorded (i j : Slot E) : (a.turn i j).exposed=a.output i j :=
  balance a.square a.cross (a.common i j)

theorem conserved {i j : Slot E} (same : (a.turn i j).exposed=a.exposed) :
    a.output i j=a.exposed := (a.recorded i j).symm.trans same

theorem prior {i j : Slot E} (returns : a.turn i j=a) (earned : a.output i j=1) :
    a.exposed=1 :=
  (a.conserved (congrArg exposed returns)).symm.trans earned

theorem no_narrow_start {r : ℕ} {i j : Slot E}
    {memory : _root_.Matrix (Fin r) (Slot E) ℝ}
    {readA readB : _root_.Matrix (Slot E) (Fin r) ℝ}
    (seed : readA*memory=a.seed) (code : readB*memory=a.code)
    (same : (a.turn i j).exposed=a.exposed) (earned : a.output i j=1) :
    2^E≤r := by
  have one : (readA+readA-readB)*memory=(1 : Square E) := by
    rw [Matrix.sub_mul,Matrix.add_mul,seed,code]
    exact (a.conserved same).symm.trans earned
  have le := Matrix.rank_mul_le_left (readA+readA-readB) memory
  rw [one,Matrix.rank_one,Fintype.card_fin] at le
  exact le.trans (Matrix.rank_le_width _)

def ReturnsTo (b : Bank E) (q : ℕ) :=
  ∃ G L : Square E, b.exposed=a.exposed+G+L ∧ Divisible q G ∧
    ∀ i j, |L i j| ≤ 1 / (2:ℝ)^q

theorem unchanged (q : ℕ) : a.ReturnsTo a q := by
  refine ⟨0,0,by simp,fun _ _ => ⟨0,by simp⟩,fun i j => ?_⟩
  rw [Matrix.zero_apply,abs_zero]
  positivity

theorem startup_bound {i j : Slot E}
    (positive : 1≤E) (bits : 4*E≤q)
    (same : a.ReturnsTo (a.turn i j) q) (earned : a.output i j=1)
    (pieces : Fin d → Piece E) (registered : (∑ t, (pieces t).matrix)=a.exposed) :
    q*2^E≤rankCost pieces q ∧ q*2^E≤sumCost pieces q := by
  obtain ⟨G,L,eq,g,l⟩ := same
  rw [a.recorded,earned,←registered] at eq
  obtain ⟨x,y⟩ := PNP.Analytic.det_window _ l (PNP.Replay.window positive bits)
  have low := PNP.WeightedDet.bound q (fun t => (pieces t).height)
    (fun t => (pieces t).matrix) G L (fun t => (pieces t).clears) g eq x y
  rw [Fintype.card_fin] at low
  exact ⟨low,low.trans (rank_le _ _)⟩

end Bank

variable {p : Bits} {n : ℕ} (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot E → Input n)

theorem before_any_round (inj : Function.Injective f) :
    (initial s P z f).exposed=1 := by
  unfold Bank.exposed
  rw [starting s P z f inj]
  abel

theorem no_free_round (inj : Function.Injective f) (positive : 1≤E)
    (bits : 4*E≤q) {i j : Slot E} (apart : i≠j)
    (parts : Fin d → Piece E)
    (old : (∑ t, (parts t).matrix)=(initial s P z f).exposed) :
    q*2^E≤rankCost parts q ∧ q*2^E≤sumCost parts q := by
  obtain ⟨out,turn,_⟩ := restart s P z f inj apart
  exact (initial s P z f).startup_bound positive bits
    (by rw [turn];exact Bank.unchanged _ _) out parts old

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Bank.balance
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Bank.recorded
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Bank.no_narrow_start
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Bank.startup_bound
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.before_any_round
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.no_free_round
