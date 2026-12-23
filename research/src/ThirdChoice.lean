import ThirdExtraction
import ThirdPermanent
import ThirdAnswer

/-! Keep the existential and universal machine quantifiers apart.
Copying defeats a universal requirement of physical rejoining, even for
a globally correct solver. A second implementation of the same answer
rule does rejoin before it issues its decision. -/
namespace CoastlineQ.Cross
open Complexity Elevator Elevator.Third
open scoped Classical
noncomputable section
variable {n : ℕ} {L : Language}

theorem permanent (D : TM n) (z : SAT.CNF) {u v : ℕ}
    (l : Wide.port z<u) (r : Wide.port z<v) :
    ¬Rejoin.equal (Cache.machine D) (Tail.base z) (Wide.word z 5) u v := by
  apply Cache.separate D _ l r
  rw [(Wide.edge z).2.1,(Wide.edge z).2.2]
  decide

theorem avoid (D : TM n) (z : SAT.CNF) : ¬timely (Cache.machine D) z := by
  rintro ⟨i,u,v,r,e,_,a,b,same,_⟩
  have t := once e.1 (Wide.cacheEvent D z).1
  exact permanent D z (t ▸ a) (t ▸ b) same

theorem preserve (h : L∈P) :
    ∃ (n : ℕ) (D : TM n) (p : Polynomial ℕ), (Cache.machine D).DecidesInTime L p.eval ∧
      ∀ z, Wide.event (Cache.machine D) z (Wide.port z) ∧ ¬timely (Cache.machine D) z := by
  obtain ⟨n,D,t,ok⟩ := mem_P_iff_decidesInTime_polynomial.mp h
  refine ⟨n,D,Polynomial.C 2*Polynomial.X+Polynomial.C 4+t,?_,
    fun z => ⟨Wide.cacheEvent D z,avoid D z⟩⟩
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] using
    Cache.preserves D ok

theorem global :
    (∃ (n : ℕ) (M : TM n) (t : Polynomial ℕ), M.DecidesInTime Circuit.closed t.eval ∧
      ∀ z, Wide.event M z (Wide.port z) ∧ ¬timely M z) ↔ P=NP := by
  constructor
  · rintro ⟨n,M,t,ok,_⟩
    exact Circuit.fixed_level.2.1.mp (mem_P_iff_decidesInTime_polynomial.mpr ⟨n,M,t,ok⟩)
  · intro e
    obtain ⟨n,D,t,ok,h⟩ := preserve (Circuit.fixed_level.2.1.mpr e)
    exact ⟨n+1,Cache.machine D,t,ok,h⟩

def yesTM := Reader.machine 0 1

theorem always (x : Bits) : Reader.answer x 0 1=true := by
  have e : Reader.data x 0=false := rfl
  simp [Reader.answer,e]

theorem clock_pair :
    (Walk.wrap yesTM).DecidesInTime Set.univ (fun k => 2*k+4+2) ∧
    (Cache.machine yesTM).DecidesInTime Set.univ (fun k => 2*k+4+2) := by
  have old : yesTM.DecidesInTime Set.univ (fun _ => 2) := by
    have e : Reader.task 0 1=Set.univ := by ext x;simp [Reader.task,always]
    rw [←e];exact Reader.actual_time (by decide)
  exact ⟨Walk.preserves _ old,Cache.preserves _ old⟩

theorem returns (z : SAT.CNF) : timely (Walk.wrap yesTM) z := by
  let x := Tail.base z
  let y := Wide.word z 5
  let t := 2*x.length+4
  let d := Wide.port z
  have big : 728<d := (Wide.clock z).2.2
  have len : x.length=d+31 := (Wide.clock z).2.1
  have width : y.length=x.length := Wide.other_length z
  have hit : arrival (Walk.wrap yesTM) x d d :=
    ⟨(Walk.trajectory yesTM x (by omega : d≤x.length+1)).1,
      fun k l => ((Walk.trajectory yesTM x (by omega : k≤x.length+1)).1).trans_lt l⟩
  have go := (Walk.trajectory yesTM x (by omega : d≤x.length+1)).2.2
  have eqx : run (Walk.wrap yesTM) x t=Walk.liftCfg yesTM (yesTM.initCfg x) :=
    sim _ (Walk.return_as _ _)
  have eqy : run (Walk.wrap yesTM) y t=Walk.liftCfg yesTM (yesTM.initCfg y) := by
    unfold t;rw [←width];exact sim _ (Walk.return_as _ _)
  have finish := Reader.finish x (p:=0) (r:=1) (by decide)
  have e : run (Walk.wrap yesTM) x (t+2)=Walk.liftCfg yesTM (Reader.endCfg 0 1 x) :=
    sim _ (Walk.resume yesTM finish.1)
  have dt : d<t := by unfold t;omega
  have joined : Rejoin.equal (Walk.wrap yesTM) x y t t := by
    rw [Rejoin.equal,eqx,eqy];rfl
  have done : (Walk.wrap yesTM).halted (run (Walk.wrap yesTM) x (t+2)) := by rw [e];rfl
  have early : pos (Walk.wrap yesTM) x t+2≤d := by rw [pos,eqx];exact le_trans (by decide : 2≤728) big.le
  exact ⟨d,t,t,2,Wide.actual hit go,(same_arrival hit (Wide.edge z).1).2,dt,dt,joined,
    done,Or.inl early⟩

theorem yes_control {bad : Language} {q : Polynomial ℕ} {f : Bits → Bits}
    (h : CorrectReduction bad q f) (p c : Bits) :
    (Pass bad q p c ↔ pairCorrect (Walk.wrap yesTM) (panel f p c)) ∧
    (Pass bad q p c ↔ pairCorrect (Cache.machine yesTM) (panel f p c)) ∧
    timely (Walk.wrap yesTM) (panel f p c) ∧ ¬timely (Cache.machine yesTM) (panel f p c) := by
  have char {m : ℕ} {D : TM m} (ok : History.Correct D Set.univ) :
      Pass bad q p c ↔ pairCorrect D (panel f p c) := by
    have yes (x : Bits) : Verdict D x true := Tail.outcome ok (iff_of_true (Set.mem_univ x) rfl)
    constructor
    · intro pass
      have good := (exact_row h p c).2.2.2.2.1.mpr pass
      refine ⟨?_,yes _⟩
      rw [decide_eq_true good];exact yes _
    · intro right
      exact (exact_row h p c).2.2.2.2.1.mp (decide_eq_true_iff.mp (unique right.1 (yes _)))
  exact ⟨char (History.correct_of_time clock_pair.1),char (History.correct_of_time clock_pair.2),
    returns _,avoid _ _⟩

end
end CoastlineQ.Cross
#print axioms CoastlineQ.Cross.global
#print axioms CoastlineQ.Cross.returns
#print axioms CoastlineQ.Cross.yes_control
