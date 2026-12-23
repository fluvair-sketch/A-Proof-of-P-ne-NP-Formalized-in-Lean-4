import ThirdRejoin

/-! A legal implementation that permanently preserves every acquired
bit. Even during the continuation it can re-read the stored input but
never change its content. Return times need not be synchronized. -/
namespace Elevator.Third.Cache
open Complexity
open Walk (board)
variable {n : ℕ} (M : TM n) (x : Bits)

theorem descending {k : ℕ} (l : k≤x.length) :
    run (machine M) x (x.length+2+k)=
      place M x (.inl 1) (x.length-k) (board x (x.length-k)) := by
  induction k with
  | zero =>
    have turn : (machine M).step (place M x (.inl 0) (x.length+1) (board x (x.length+1)))=
        some (place M x (.inl 1) x.length (board x x.length)) :=
      move M x 0 (x.length+1) (d:=false) (q:=.inl 1)
        (by simp [Walk.plan,Fiber.blank x]) (fun _ => Nat.succ_pos _)
        (retreat x _ false 0 (fun _ => Nat.succ_pos _))
    change run (machine M) x (x.length+1+1)=place M x (.inl 1) x.length (board x x.length)
    rw [next,at_time M x le_rfl,complete,tick,turn];rfl
  | succ k ih =>
    let u := x.length-(k+1)
    have e : x.length-k=u+1 := by unfold u;omega
    have s : (machine M).step (place M x (.inl 1) (u+1) (board x (u+1)))=
        some (place M x (.inl 1) u (board x u)) :=
      move M x 1 (u+1) (d:=false) (q:=.inl 1)
        (by simp [Walk.plan,Walk.not_marker x (Nat.succ_pos u)]) (fun _ => Nat.succ_pos _)
        (retreat x _ false 1 (fun _ => Nat.succ_pos _))
    rw [←Nat.add_assoc,next,ih (by omega),e,tick,s];rfl

theorem almost : run (machine M) x (2*x.length+3)=place M x (.inl 2) 1 (board x 1) := by
  have s : (machine M).step (place M x (.inl 1) 0 (board x 0))=
      some (place M x (.inl 2) 1 (board x 1)) :=
    move M x 1 0 (d:=true) (q:=.inl 2) rfl (by decide) (retreat x 0 true 1 (by decide))
  rw [show 2*x.length+3=x.length+2+x.length+1 by omega,next,descending M x le_rfl,
    Nat.sub_self,tick,s];rfl

theorem simulated (t : ℕ) :
    ∃ aux, run (machine M) x (2*x.length+4+t)=
      liftCfg M (TM.retargetWrap M aux (run M x t)) := by
  obtain ⟨s,le,path,actual⟩ := real M x t
  obtain ⟨aux,simulated⟩ := TM.retargetInput_reachesIn_of_reachesIn M path
    (Tape.StartInvariant.init_ofBool x) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil (board x 0)
  rw [←TM.retargetInitCfg_eq_retargetWrap] at simulated
  have u := (machine M).reachesIn_trans (handoff M x) (follows M simulated)
  have e : run (machine M) x (2*x.length+4+s)=
      liftCfg M (TM.retargetWrap M aux (run M x t)) := sim _ u
  refine ⟨aux,?_⟩
  rcases actual with rfl|stop
  · exact e
  · have halt : (machine M).halted (run (machine M) x (2*x.length+4+s)) := by
      rw [e]
      exact congrArg Sum.inr stop
    exact (after _ _ (Nat.add_le_add_left le _) halt).trans e

theorem permanent {p t : ℕ} (seen : p<t) :
    ((run (machine M) x t).work (Fin.last n)).cells p=tape x p := by
  by_cases early : t≤x.length+1
  · exact paid M x seen early
  by_cases back : t≤2*x.length+2
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x.length+2≤t)
    rw [descending M x (by omega : k≤x.length)]
    simp only [place,Fin.val_last,lt_self_iff_false,ite_false]
    rfl
  by_cases last : t=2*x.length+3
  · rw [last,almost]
    simp only [place,Fin.val_last,lt_self_iff_false,ite_false]
    rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*x.length+4≤t)
  obtain ⟨aux,h⟩ := simulated M x k
  rw [h]
  change ((TM.retargetWrap M aux (run M x k)).work (Fin.last n)).cells p=_
  rw [show (TM.retargetWrap M aux (run M x k)).work (Fin.last n)=(run M x k).input
      from TM.retargetWrap_work_last M aux _,input]

theorem separate {y : Bits} {u v p : ℕ}
    (left : p<u) (right : p<v) (diff : tape x p≠tape y p) :
    ¬Rejoin.equal (machine M) x y u v := by
  intro h
  have e := congrArg (fun z : Local (n+1) (machine M).Q =>
    (z.2.2.1 (Fin.last n)).cells p) h
  exact diff ((permanent M x left).symm.trans (e.trans (permanent M y right)))

end Elevator.Third.Cache
#print axioms Elevator.Third.Cache.simulated
#print axioms Elevator.Third.Cache.permanent
#print axioms Elevator.Third.Cache.separate
