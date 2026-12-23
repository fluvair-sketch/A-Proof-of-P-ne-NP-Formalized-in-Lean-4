import OwnStrictProbe
import OwnNeedleMachinePrefix

/-! Physical realization of the first distinguishing probe. The
input cells need not agree. The states, input positions, work tapes
and output tapes are synchronized all the way through the state just
before that probe. All earlier physical reads also agree. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k) (p : Bits) {x z : Bits} {a b s tx tz : ℕ}
    {u v f g : Cfg k M.Q}

theorem sync (first : FirstRead (skip M p) x z a b)
    (le : s≤2*p.length+3+b) (ru : M.reachesIn s (M.initCfg (pair p x)) u)
    (rv : M.reachesIn s (M.initCfg (pair p z)) v) : project M u=project M v := by
  rw [←state_eq M p ru,←state_eq M p rv]
  by_cases early : s≤2*p.length+3
  · exact public_state M p x z early
  have e := (first.states (s-(2*p.length+3)) (by omega)).symm
  rwa [skip_state,skip_state,Nat.add_sub_of_le (by omega : 2*p.length+3≤s)] at e

private theorem current (r : M.reachesIn s (M.initCfg (pair p x)) u) :
    u.input.read=readAt p u.input.head (x[offset p u.input.head]?) := by
  rw [Tape.read,TM.input_cells_eq_of_reachesIn r]
  exact (input p x _).symm

private theorem address (r : M.reachesIn s (M.initCfg (pair p x)) u)
    (eq : s=2*p.length+3+b) :
    (skip M p).ask ((skip M p).state x b)=offset p u.input.head := by
  rw [skip_state,←eq,state_eq M p r]
  rfl

theorem offset_eq (i : ℕ) : offset p (2*p.length+3+i)=i := by
  rw [offset,delimit_length]
  omega

theorem earlier (first : FirstRead (skip M p) x z a b) (lt : s<2*p.length+3+b)
    (ru : M.reachesIn s (M.initCfg (pair p x)) u)
    (rv : M.reachesIn s (M.initCfg (pair p z)) v) :
    project M u=project M v ∧ u.input.read=v.input.read ∧
      u.input.head≠2*p.length+3+a ∧ v.input.head≠2*p.length+3+a := by
  have same := sync M p first lt.le ru rv
  have heads : u.input.head=v.input.head := congrArg Memory.pos same
  refine ⟨same,?_⟩
  rw [current M p ru,current M p rv,←heads]
  by_cases short : s<2*p.length+3
  · have low := speed M p x s
    rw [state_eq M p ru] at low
    change u.input.head≤s at low
    refine ⟨?_,by omega,by omega⟩
    cases eq : u.input.head with
    | zero => rfl
    | succ j =>
      have inside : j<(delimit p).length := by rw [delimit_length];omega
      simp only [readAt,ite_eq_left inside]
  let i := s-(2*p.length+3)
  have atTime : s=2*p.length+3+i := by unfold i;omega
  obtain ⟨_,miss,read⟩ := first.history i (by omega)
  rw [address M p ru atTime] at miss
  rw [address M p ru atTime,address M p rv atTime,←heads] at read
  have avoid : u.input.head≠2*p.length+3+a := by
    intro here
    exact miss ((congrArg (offset p) here).trans (offset_eq p a))
  exact ⟨congrArg (readAt p u.input.head) read.symm,avoid,avoid⟩

private theorem locate (positive : 0<a) {bit : Bool} (h : x[a]?=some bit)
    (r : M.reachesIn (2*p.length+3+b) (M.initCfg (pair p x)) u)
    (ask : (skip M p).ask ((skip M p).state x b)=a) :
    u.input.head=2*p.length+3+a ∧ u.input.read=Γ.ofBool bit := by
  rw [address M p r rfl,offset,delimit_length] at ask
  have pos : u.input.head=2*p.length+3+a := by omega
  refine ⟨pos,?_⟩
  rw [current M p r,pos,offset_eq,h,show 2*p.length+3+a=2*p.length+2+a+1 by omega,
    readAt,ite_eq_right (by rw [delimit_length];omega : ¬2*p.length+2+a<(delimit p).length)]
  rfl

theorem physical (positive : 0<a) (hi : x[a]?=some true) (lo : z[a]?=some false)
    (rx : M.reachesIn tx (M.initCfg (pair p x)) f) (hx : M.halted f)
    {yx : Bits} (ox : f.output.HasOutput yx)
    (rz : M.reachesIn tz (M.initCfg (pair p z)) g) (hz : M.halted g)
    {yz : Bits} (oz : g.output.HasOutput yz)
    (first : FirstRead (skip M p) x z a b) :
    let d := 2*p.length+3+b
    d<tx ∧ d<tz ∧ ∃ u v,
      M.reachesIn d (M.initCfg (pair p x)) u ∧
      M.reachesIn d (M.initCfg (pair p z)) v ∧
      u.state≠M.qhalt ∧ v.state≠M.qhalt ∧ project M u=project M v ∧
      u.input.head=2*p.length+3+a ∧ v.input.head=2*p.length+3+a ∧
      u.input.read=Γ.one ∧ v.input.read=Γ.zero := by
  let d := 2*p.length+3+b
  have limits := first.before
  rw [shifted_depth M p rx hx ox,shifted_depth M p rz hz oz] at limits
  have xlt : d<tx := by unfold d;omega
  have zlt : d<tz := by unfold d;omega
  obtain ⟨u,ru,_⟩ := TM.reachesIn_prefix_internal rx xlt.le
  obtain ⟨v,rv,_⟩ := TM.reachesIn_prefix_internal rz zlt.le
  obtain ⟨i,one⟩ := locate M p positive hi ru first.address.1
  obtain ⟨j,zero⟩ := locate M p positive lo rv first.address.2
  exact ⟨xlt,zlt,u,v,ru,rv,fun e => xlt.not_ge (M.reachesIn_le_halt rx ru e),
    fun e => zlt.not_ge (M.reachesIn_le_halt rz rv e),
    sync M p first le_rfl ru rv,i,j,one,zero⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.sync
#print axioms CoastlineQ.Own.Needle.earlier
#print axioms CoastlineQ.Own.Needle.physical
