import OwnExpandDouble

/-! Exact prefix, padding and final head positions. At group boundary
m the next doubling costs 2m extra writes. Summing these costs uses
the difference between the final and initial unary lengths. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

variable (c : ℕ) (x : List Bool)

theorem grouped (hc : 0<c) (p : ℕ) (b : Bool) (r : Fin (c+1)) (m : ℕ) (hr : r.val<c) :
    let k := (r.val+p)/c
    let v := m*2^k
    ∃ t side rem, t+2*m=p+k+2*v ∧
      (printer c).reachesIn t (count c x p b r m) (count c x 0 side rem v) := by
  dsimp only
  induction p generalizing r b m with
  | zero =>
    simp only [Nat.add_zero,Nat.div_eq_of_lt hr,pow_zero,Nat.mul_one]
    exact ⟨0,b,r,by omega,.zero⟩
  | succ p ih =>
    by_cases next : r.val+1<c
    · obtain ⟨t,s,l,fee,path⟩ := ih b ⟨r.val+1,by omega⟩ m next
      dsimp only at fee
      rw [show r.val+(p+1)=r.val+1+p by omega]
      exact ⟨t+1,s,l,by omega,.step (single c x p b r m next) path⟩
    have e : (r.val+(p+1))/c=p/c+1 := by
      rw [show r.val+(p+1)=p+c by omega,Nat.add_div_right _ hc]
    obtain ⟨t,s,l,fee,path⟩ := ih (!b) 0 (2*m) hc
    simp only [Fin.val_zero,Nat.zero_add] at fee path
    rw [e,show m*2^(p/c+1)=2*m*2^(p/c) by rw [pow_succ];ring]
    exact ⟨2*m+2+t,s,l,by omega,
      (printer c).reachesIn_trans (double c x p b r m next) path⟩

def atHome (x y : List Bool) (b : Bool) (m p : ℕ) :=
  cfg (c:=c) .home (ready x) (pairReg b m) (tape y p)

def result (x y : List Bool) (b : Bool) (m : ℕ) :=
  cfg (c:=c) .stop (ready x) (pairReg b m) (ready y)

theorem home (y : List Bool) (b : Bool) (m p : ℕ) :
    (printer c).reachesIn (p+1) (atHome c x y b m p) (result c x y b m) := by
  have idle : go .stay (ready x)=ready x := steady x 0
  induction p with
  | zero =>
    have h : (printer c).step (atHome c x y b m 0)=some (result c x y b m) := by
      rw [atHome,tick]
      · have first : (tape y 0).read=Γ.start := rfl
        simp only [rule,first,ite_true,effect,idle,rest,result]
        rfl
      intro e;cases e
    exact .step h .zero
  | succ p ih =>
    refine .step ?_ ih
    rw [atHome,tick]
    · have ne : (tape y (p+1)).read≠Γ.start :=
        Tape.init_ofBool_cells_ne_start y _ (Nat.succ_pos _)
      simp only [rule,ne,ite_false,effect,idle,rest,rewind,atHome]
    intro e;cases e

theorem endLoop (b : Bool) (r : Fin (c+1)) (m : ℕ) :
    (printer c).reachesIn ((zeros x m).length+2) (count c x 0 b r m)
      (result c x (zeros x m) b m) := by
  refine .step ?_ (home c x (zeros x m) b m (zeros x m).length)
  rw [count,tick]
  · have first : (tape x 0).read=Γ.start := rfl
    simp only [rule,first,ite_true,effect,progress,rest,pen,rewind,atHome]
    rfl
  intro e;cases e

def duration (c n : ℕ) := 5*n+n/c+3*2^(n/c)+6

theorem print (hc : 0<c) :
    ∃ z, (printer c).reachesIn (duration c x.length) ((printer c).initCfg x) z ∧
      (printer c).halted z ∧ z.input=ready x ∧ z.output=ready (page c x) := by
  obtain ⟨t,s,r,fee,path⟩ := grouped c x hc x.length false 0 1 hc
  simp only [Fin.val_zero,Nat.zero_add,Nat.one_mul] at fee path
  have run := (printer c).reachesIn_trans ((printer c).reachesIn_trans (header c x) path)
    (endLoop c x s r (2^(x.length/c)))
  have time : 2*x.length+4+t+((zeros x (2^(x.length/c))).length+2)=duration c x.length := by
    rw [width,duration]
    omega
  rw [time] at run
  exact ⟨_,run,rfl,rfl,rfl⟩

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.print
