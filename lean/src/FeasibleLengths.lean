import FeasiblePins

/-! Do arbitrary independent facts about the length close the remaining
gap? The equal-length fork theorem lets us answer exactly, without
assuming that a general NP reduction preserves sizes. -/
namespace KnotRoundTrip.Next.Feasible.Pins
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests
open PNP.TriangleSimulation (signature CapturedAt)
open PNP.Observation (AgreeOn)
open Stars (W)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def word (q : Query) := build (packed (child q false))
def output (v : W) (q : Query) := run v (word q)

theorem forced {q : Query} {b : Bool} (h : Forced q b) :
    (∃ φ : CNF, word q=φ.encode ∧ φ.Is3CNF) ∧ (word q∈SAT.language ↔ false=b) := by
  obtain ⟨a,t,m⟩ := (h.2 b).mpr rfl
  obtain ⟨φ,e,_,_⟩ := t.1
  have shape := (ThreeSAT.Syntax.encode_mem_language_iff φ).mp (e ▸ t.2)
  let v := q.2++[false]
  have r : v.length≤q.1.length+1 := by
    have same : v.length=(child q b).2.length := by simp [v,child,LiveFork.append]
    rw [same]
    exact m.length_le.trans (ThreeSAT.witness_length_le _ _ t)
  have l : word q∈SAT.language ↔ yes (child q false) := live (w:=v) e shape r
  refine ⟨⟨φ++extra v,?_,?_⟩,l.trans (h.2 _)⟩
  · change build (pair q.1 v)=_
    rw [build,pairFst_pair,pairSnd_pair,show q.1=φ.encode from e,CNF.encode_append]
  intro c a
  exact (List.mem_append.mp a).elim (shape c) (legal v c)

theorem equal {q r : Query} (h : Physical q r) (l : Forced q false) (m : Forced r true)
    (v : W) : (output v q).length=(output v r).length := by
  obtain ⟨e,t,_⟩ := lengths h
  have width : (word q).length=(word r).length := by
    have p : (q.2++[false]).length=(r.2++[false]).length := by simp [t]
    simp only [word,build,packed,child,LiveFork.append,pairFst_pair,pairSnd_pair,
      List.length_append,e,size p]
  obtain ⟨φ,b,c⟩ := (forced l).1
  obtain ⟨ψ,d,g⟩ := (forced m).1
  have x : ThreeSAT.reduction (word q)=word q := (Twin.direct b c).trans b.symm
  have y : ThreeSAT.reduction (word r)=word r := (Twin.direct d g).trans d.symm
  simp only [output,run,padded,NameSwap.panel,NameSwap.jobsFor,Elevator.Middle.board,
    Elevator.Middle.jobs,pair_length,x,y,List.length_replicate,List.length_append,width]

theorem watch (B : Finset ↥P) (v : W) :
    ∃ k, ∀ p q, exposed k p=exposed k q → AgreeOn B (output v p) (output v q) := by
  have f := mem_FP_comp build_fp (poly v)
  have t (L : ↥P) := (test_iff _).mp (mem_P_preimage f L.property)
  choose m r using t
  let k := B.sup m
  refine ⟨k,fun p q h T a => ?_⟩
  have e : view k (child p false)=view k (child q false) :=
    congrFun (congrArg Prod.snd h) false
  have same : signature k (packed (child p false))=signature k (packed (child q false)) := e
  have c := (r T).mono (Finset.le_sup (f:=m) a)
  exact decide_eq_decide.mp (c.constant_on_types same)

theorem produce (h : P≠NP) (B : Finset ↥P) (v : W) :
    ∃ p q : Query, output v p∈obstruction ∧ output v q∉obstruction ∧
      (output v p).length=(output v q).length ∧ AgreeOn B (output v p) (output v q) := by
  obtain ⟨k,t⟩ := watch B v
  let s := SixPorts.asScreen Ports.rack
  obtain ⟨p,q,_,l,m,u,e⟩ := Ports.criterion.mp (Positive.Lap.r1_strength.mpr h) k
  have a := s.carries p false l
  have b := s.carries q true m
  exact ⟨_,_,(reflects v _).mpr ((forced a).2.mpr rfl),
    fun r => Bool.false_ne_true ((forced b).2.mp ((reflects _ _).mp r)),
    equal u a b v,t _ _ e⟩

theorem exact_length :
    (∀ v, ∀ B : Finset ↥P, ∃ x y : W, x∈obstruction ∧ y∉obstruction ∧
      x.length=y.length ∧ AgreeOn B x y ∧
      (∃ a, x=run v a) ∧ ∃ b, y=run v b) ↔ P≠NP := by
  constructor
  · intro all eq
    have p : obstruction∈P := eq.symm ▸ Spot.Ordered.complete_problem.2.1.1
    let T : ↥P := ⟨obstruction,p⟩
    obtain ⟨x,y,h,n,_,a,_⟩ := all [] {T}
    exact n ((a T (Finset.mem_singleton_self _)).mp h)
  intro sep v B
  obtain ⟨p,q,h,t,l,r⟩ := produce sep B v
  exact ⟨_,_,h,t,l,r,⟨word p,rfl⟩,word q,rfl⟩
end
end KnotRoundTrip.Next.Feasible.Pins
