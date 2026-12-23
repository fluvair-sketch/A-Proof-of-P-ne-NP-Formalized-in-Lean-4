import ThirdCache

/-! Exact schedule on all input lengths, including zero. The jth
recorded input cell has its actual value at the end of that same
step and remains on the copied tape throughout repositioning. -/
namespace Elevator.Third.Cache
open Complexity
open Walk (board empty nonblank plan)
variable {n : ℕ} (M : TM n) (x : Bits)

theorem start : place M x (.inl 0) 0 (partialTape x 0)=(machine M).initCfg x := by
  rw [zero]
  refine Cfg.ext ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · funext i
    change (if i.val<n then empty 0 else Tape.init [])=Tape.init []
    split <;> rfl
  · rfl

theorem forward {j : ℕ} (le : j≤x.length+1) :
    (machine M).reachesIn j ((machine M).initCfg x) (place M x (.inl 0) j (partialTape x j)) := by
  induction j with
  | zero => rw [start];exact .zero
  | succ j ih =>
    apply TM.reachesIn_snoc (ih (by omega))
    exact move M x 0 j (d:=true) (q:=.inl 0)
      (by simp [plan,nonblank x (Nat.le_of_succ_le_succ le)]) (by simp) (write x j)

theorem back (j : ℕ) :
    (machine M).reachesIn (j+2) (place M x (.inl 1) j (board x j))
      (place M x (.inr M.qstart) 0 (board x 0)) := by
  induction j with
  | zero =>
    have s : (machine M).step (place M x (.inl 1) 0 (board x 0))=
        some (place M x (.inl 2) 1 (board x 1)) :=
      move M x 1 0 (d:=true) (q:=.inl 2) rfl (by decide) (retreat x 0 true 1 (by decide))
    have t : (machine M).step (place M x (.inl 2) 1 (board x 1))=
        some (place M x (.inr M.qstart) 0 (board x 0)) :=
      move M x 2 1 (d:=false) (q:=.inr M.qstart) rfl (by decide) (retreat x 1 false 2 (by decide))
    exact .step s (.step t .zero)
  | succ j ih =>
    have t : (machine M).step (place M x (.inl 1) (j+1) (board x (j+1)))=
        some (place M x (.inl 1) j (board x j)) :=
      move M x 1 (j+1) (d:=false) (q:=.inl 1)
        (by simp [plan,Walk.not_marker x (Nat.succ_pos j)]) (fun _ => Nat.succ_pos _)
        (retreat x _ false 1 (fun _ => Nat.succ_pos _))
    exact .step t ih

theorem ready :
    (machine M).reachesIn (2*x.length+4) ((machine M).initCfg x)
      (place M x (.inr M.qstart) 0 (board x 0)) := by
  have emptyEnd : tape x (x.length+1)=Γ.blank := by
    rw [tape,Tape.init_cells_succ,List.getElem?_map,List.getElem?_eq_none le_rfl];rfl
  have flip : (machine M).step (place M x (.inl 0) (x.length+1) (board x (x.length+1)))=
      some (place M x (.inl 1) x.length (board x x.length)) :=
    move M x 0 (x.length+1) (d:=false) (q:=.inl 1)
      (by simp [plan,emptyEnd]) (fun _ => Nat.succ_pos _)
      (retreat x _ false 0 (fun _ => Nat.succ_pos _))
  have way := forward M x le_rfl
  rw [complete] at way
  have r := (machine M).reachesIn_trans way (.step flip (back M x x.length))
  rwa [show x.length+1+(x.length+2+1)=2*x.length+4 by omega] at r

theorem at_time {j : ℕ} (le : j≤x.length+1) :
    run (machine M) x j=place M x (.inl 0) j (partialTape x j) :=
  sim _ (forward M x le)

theorem position {j : ℕ} (le : j≤x.length+1) :
    pos (machine M) x j=j ∧ read (machine M) x j=tape x j ∧
      ¬(machine M).halted (run (machine M) x j) := by
  rw [read_at,pos,at_time M x le]
  exact ⟨rfl,rfl,by intro e;cases e⟩

theorem paid {p t : ℕ} (seen : p<t) (le : t≤x.length+1) :
    ((run (machine M) x t).work (Fin.last n)).cells p=tape x p := by
  rw [at_time M x le]
  simp only [place,Fin.val_last,lt_self_iff_false,ite_false,partialTape,seen,or_true,ite_true]

theorem retained (p : ℕ) :
    ((run (machine M) x (2*x.length+4)).work (Fin.last n)).cells p=tape x p := by
  rw [show run (machine M) x (2*x.length+4)=_ from sim _ (ready M x)]
  simp only [place,Fin.val_last,lt_self_iff_false,ite_false]
  rfl

end Elevator.Third.Cache
#print axioms Elevator.Third.Cache.ready
#print axioms Elevator.Third.Cache.paid
#print axioms Elevator.Third.Cache.retained
