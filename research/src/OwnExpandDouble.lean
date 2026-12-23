import OwnExpandHeader

/-! Each mark in the source register is erased and replaced by two
marks in the other register. It also produces one new output bit. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

variable (c : ℕ) (x : List Bool) (p : ℕ) (b : Bool)

def harvest (m s a : ℕ) :=
  cfg (c:=c) (.take b) (tape x (p+1)) (duo b (top m) (tall s)) (pen (zeros x a))

theorem transfer (m s a : ℕ) :
    (printer c).reachesIn (2*m+1) (harvest c x p b m s a)
      (cfg (.count (!b) 0) (tape x p) (pairReg (!b) (s+2*m)) (pen (zeros x (a+m)))) := by
  induction m generalizing s a with
  | zero =>
    have step : (printer c).step (harvest c x p b 0 s a)=some
        (cfg (.count (!b) 0) (tape x p) (pairReg (!b) s) (pen (zeros x a))) := by
      rw [harvest,tick]
      · have eq : (top 0).read=Γ.start := rfl
        simp only [rule,pick,eq,ite_true,effect,retreat,idle,top_reset,tall_hold,pen_hold,pairReg]
        rw [swap b]
      intro e;cases e
    exact .step step .zero
  | succ m ih =>
    let mid := cfg (c:=c) (.twice b) (tape x (p+1)) (duo b (tall m) (tall (s+1)))
      (pen (zeros x (a+1)))
    have e : (printer c).step (harvest c x p b (m+1) s a)=some mid := by
      rw [harvest,tick]
      · have ne : (top (m+1)).read≠Γ.start := regCells_ne_start (Nat.succ_pos _)
        simp only [rule,pick,ne,ite_false,effect,steady,both,top_less,tall_more,append,more,mid]
      intro h;cases h
    have g : (printer c).step mid=some (harvest c x p b m (s+2) (a+1)) := by
      unfold mid
      rw [tick]
      · simp only [rule,effect,steady,both,tall_back,tall_more,pen_hold,harvest]
      intro h;cases h
    have tail := ih (s+2) (a+1)
    rw [show s+2+2*m=s+2*(m+1) by omega,show a+1+m=a+(m+1) by omega] at tail
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega]
    exact .step e (.step g tail)

theorem double (r : Fin (c+1)) (m : ℕ) (full : ¬r.val+1<c) :
    (printer c).reachesIn (2*m+2) (count c x (p+1) b r m)
      (count c x p (!b) 0 (2*m)) := by
  have a : (printer c).step (count c x (p+1) b r m)=some (harvest c x p b m 0 m) := by
    rw [count,tick]
    · have ne : (tape x (p+1)).read≠Γ.start := Tape.init_ofBool_cells_ne_start x _ (Nat.succ_pos _)
      simp only [rule,ne,ite_false,dite_eq_right full,effect,steady,pairReg,both,
        tall_back,tall_hold,pen_hold,harvest]
    intro h;cases h
  have rest := transfer c x p b m 0 m
  rw [Nat.zero_add,←two_mul] at rest
  exact .step a rest

theorem single (r : Fin (c+1)) (m : ℕ) (small : r.val+1<c) :
    (printer c).step (count c x (p+1) b r m)=
      some (count c x p b ⟨r.val+1,by omega⟩ m) := by
  rw [count,tick]
  · have ne : (tape x (p+1)).read≠Γ.start := Tape.init_ofBool_cells_ne_start x _ (Nat.succ_pos _)
    simp only [rule,ne,ite_false,dite_eq_left small,effect,retreat,rest,pen_hold,count]
  intro h;cases h

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.double
#print axioms CoastlineQ.Own.Expand.single
