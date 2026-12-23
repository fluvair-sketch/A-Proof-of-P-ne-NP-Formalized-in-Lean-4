import CutPrice

/-! Transfer to the library's deterministic multi-tape TM. Its
control at a crossing contains all work tapes and their heads
within the actual decision space bound, together with the output.
Only the input cells themselves stay on either side; they may
be visited and revisited. The simulation keeps the input head
position and advances by one physical step. -/
namespace Elevator.Horizontal
open Complexity Finset KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {n k : ℕ} {M : TM k} {h : Bits} {T S : ℕ → ℕ} {L : Language}

def stopped (M : TM k) (z : Bits) (t : ℕ) :=
  ∃ c, M.reachesIn t (M.initCfg z) c ∧ M.halted c

theorem unique_time {x y z : Cfg k M.Q} {i j : ℕ} (a : M.reachesIn i x y)
    (b : M.reachesIn j x z) (p : M.halted y) (q : M.halted z) : i=j := by
  induction a generalizing j with
  | zero =>
    cases b with
    | zero => rfl
    | step step _ =>
      rw [TM.step,ite_eq_left p] at step
      exact absurd step (by nofun)
  | step move _ ih =>
    cases b with
    | zero =>
      rw [TM.step,ite_eq_left q] at move
      exact absurd move (by nofun)
    | step next rest =>
      rw [Option.some_inj.mp (next.symm.trans move)] at rest
      exact congrArg Nat.succ (ih rest p)

theorem physical (law : family h L n) (run : M.DecidesInTimeSpace L T S) :
    let P := Multiple.single M (S (N h n))
    ∃ t : Data n → ℕ, Correct P h t ∧
      (∀ u j, stopped M (print h u u) j ↔ j=t u) ∧
      (∀ u, t u≤T (N h n)) := by
  intro P
  have one (u : Data n) :
      ∃ j, positive P (print h u u) j ∧ (∀ r, stopped M (print h u u) r ↔ r=j) ∧
        j≤T (N h n) := by
    let x := print h u u
    obtain ⟨c,j,le,a,b,p,_⟩ := run.2 x
    have size : x.length=N h n := length h u u
    have bound := run.1 x
    have space : ∀ d, M.reaches (M.initCfg x) d → d.WithinDecisionSpace x.length (S (N h n)) := by
      rw [← size];exact bound
    have sim := Multiple.simulation space a b
    have good : c.output.cells 1=Γ.one := p ((law u u).mpr rfl)
    refine ⟨j,?_,fun r => ?_,by rwa [size] at le⟩
    · exact sim.trans (by simp [good])
    · exact ⟨fun ⟨_,start,endAt⟩ => unique_time start a endAt b,fun e => e.symm ▸ ⟨_,a,b⟩⟩
  choose t pos actual cap using one
  refine ⟨t,⟨pos,?_⟩,actual,cap⟩
  intro u v j a
  obtain ⟨_,_,e⟩ := Multiple.local_step run (N h n) _ (length h u v)
  by_contra neq
  have no : print h u v∉L := mt (law u v).mp neq
  rw [decide_eq_true no] at e
  exact Bool.false_ne_true (Tape.consistent a e)

theorem total_cost (law : family h L n) (run : M.DecidesInTimeSpace L T S) :
    n*count n ≤ Multiple.exponent M (S (N h n))*T (N h n) := by
  obtain ⟨t,q,_,lim⟩ := physical law run
  let P := Multiple.single M (S (N h n))
  let b := Multiple.exponent M (S (N h n))
  have cap : P.states≤2^b := (Nat.le_succ _).trans (Multiple.width M _)
  have m := mean q cap
  have high : ∑ u, price P h t u≤2^n*T (N h n) := by
    have e := sum_le_sum (s:=univ) (fun u _ => (bounded P h t u).trans (lim u))
    simpa only [sum_const,card_univ,number,smul_eq_mul] using e
  have e := m.trans (Nat.mul_le_mul_left _ high)
  rw [mul_left_comm b] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.two_pow_pos _)

theorem product (law : family h L n) (run : M.DecidesInTimeSpace L T S) :
    n*count n ≤ Multiple.constant M*((S (N h n)+1)*T (N h n)) := by
  rw [← mul_assoc]
  exact (total_cost law run).trans (Nat.mul_le_mul_right _ (Multiple.linear M _))

theorem p_board (run : M.DecidesInTimeSpace Middle.language T S) (n : ℕ) :
    n*(4*n+3) ≤ Multiple.constant M*((S (12*n+12)+1)*T (12*n+12)) := by
  have e := product (both_models n).1 run
  rw [(both_models n).2.1] at e
  exact e

theorem np_board (run : M.DecidesInTimeSpace Middle.original T S) (n : ℕ) :
    n*(4*n+3) ≤ Multiple.constant M*((S (12*n+174)+1)*T (12*n+174)) := by
  have e := product (both_models n).2.2.1 run
  rw [(both_models n).2.2.2] at e
  exact e

theorem at_all_stops (law : family h L n) (run : M.DecidesInTimeSpace L T S) (pos : 0<n) :
    let P := Multiple.single M (S (N h n))
    let b := Multiple.exponent M (S (N h n))
    ∃ t : Data n → ℕ, Correct P h t ∧
      (∀ u j, stopped M (print h u u) j ↔ j=t u) ∧
      (∀ u, count n ≤ price P h t u ∧ price P h t u ≤ t u) ∧
      (2^n*(n*count n) ≤ b * ∑ u, price P h t u) ∧
      ∀ r, ∃ bad : Finset (Data n), bad.card ≤ count n*2^(b*r) ∧
        ∀ u∉bad, (∀ i, r<toll P h t i u) ∧ count n*(r+1) ≤ t u ∧
          ∀ j<count n*(r+1), ∃! q, barrier P h t j u q := by
  intro P b
  obtain ⟨t,q,actual,_⟩ := physical law run
  have cap : P.states≤2^b := (Nat.le_succ _).trans (Multiple.width M _)
  refine ⟨t,q,actual,fun u => ⟨everyone q pos u,bounded _ _ _ _⟩,mean q cap,fun r => ?_⟩
  obtain ⟨bad,x,y⟩ := unavoidable q r
  exact ⟨bad,x.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left cap r).trans_eq
    (pow_mul _ _ _).symm)),y⟩

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.unique_time
#print axioms Elevator.Horizontal.physical
#print axioms Elevator.Horizontal.p_board
#print axioms Elevator.Horizontal.np_board
#print axioms Elevator.Horizontal.at_all_stops
