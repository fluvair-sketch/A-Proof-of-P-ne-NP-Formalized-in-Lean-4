import OracleScan
import Complexitylib.Models.TuringMachine.Internal
import Complexitylib.Models.TuringMachine.OutputBounds
import Complexitylib.Asymptotics.PolyBound

/-! On the pinned OracleTM, a polynomial-time many-one reduction to
a Boolean oracle really is a polynomial-time decision procedure.
The cost includes constructing the whole query, rewinding and scanning.
An upper bound is three times the preprocessor time plus four. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open Relative (W fast)
open scoped Classical
noncomputable section

variable {n : ℕ} (M : TM n) (A : BooleanOracle)
theorem prepend {x y : OracleCfg n (printer M).Q} {m t : ℕ} {d : Bool}
    (p : (printer M).reachesIn A t x y) (q : delivered M A y m d) :
    delivered M A x (m+t) d := by
  induction p with
  | zero => exact q
  | step h _ ih => exact precede M A h (ih q)

theorem finished {x : W} {y : Cfg n M.Q} {t : ℕ} {w : W}
    (r : M.reachesIn t (M.initCfg x) y) (s : M.halted y) (o : y.output.HasOutput w) :
    ∃ k, k≤3*t+4 ∧ delivered M A ((printer M).initCfg x) k (A w) := by
  obtain ⟨q,f,h⟩ := simulate M r A (o:=Tape.init []) (.inl rfl)
  have start : y.output.StartInvariant :=
    ⟨TM.output_cells_zero_eq_start_of_reachesIn r rfl,
      TM.output_cells_ne_start_of_reachesIn r Tape.StartInvariant.init_nil.2⟩
  have k := prepend M A h (stopped M A start o f s)
  have len := TM.output_length_le_of_reachesIn r o
  have mv : y.output.head≤0+t := M.output_head_reachesIn_bound r
  exact ⟨_,by omega,k⟩

def use (A : BooleanOracle) (f : W → W) : Language := {x | A (f x)=true}

theorem decides {f : W → W} {T : ℕ → ℕ} (p : M.ComputesInTime f T) :
    (printer M).DecidesInTime A (use A f) (fun n => 3*T n+4) := by
  intro x
  obtain ⟨y,t,e,r,h,a⟩ := p x
  obtain ⟨k,b,v,l,q,o⟩ := finished M A r h a
  refine ⟨v,k,by dsimp;omega,l,q,?_⟩
  rw [o]
  change (A (f x)=true → _) ∧ (¬A (f x)=true → _)
  cases A (f x) <;> simp [Γ.ofBool]

theorem efficient {f : W → W} (p : f∈FP) : fast A (use A f) := by
  obtain ⟨_,r,N,T,h,v⟩ := p
  obtain ⟨d,_,t⟩ := PNP.ClockBridge.shifted_clock v
  have tb : PolyBound T := (((PolyBound.id.add (PolyBound.const 2)).pow d)).mono t
  obtain ⟨k,g⟩ := (((PolyBound.const 3).mul tb).add (PolyBound.const 4)).bigO
  exact ⟨r,k,printer N,_,g,decides N A h⟩

theorem join {L : Language} {f : W → W} (p : f∈FP) (q : ∀ x, A (f x)=true ↔ x∈L) :
    fast A L := by
  have same : use A f=L := Set.ext q
  exact same ▸ efficient A p

end
end KnotRoundTrip.Next.OracleControl
