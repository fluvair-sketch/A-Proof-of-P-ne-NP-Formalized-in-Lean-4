import ThirdPassage

/-! Two runs of the SAME machine. The return times may be chosen
separately. After the writable states rejoin, opposite decisions
force a new concrete differing read before the first run can halt. -/
namespace Elevator.Third.Rejoin
open Complexity
open scoped Classical
noncomputable section
variable {n u v r p i j : ℕ} {M : TM n} {x y : Bits} {a b : Bool}

def equal (M : TM n) (x y : Bits) (u v : ℕ) :=
  localPart (run M x u)=localPart (run M y v)
def follows (M : TM n) (x y : Bits) (u v r : ℕ) :=
  ∀ k<r, read M x (u+k)=read M y (v+k)

theorem advance (h : equal M x y u v) (e : follows M x y u v r) :
    equal M x y (u+r) (v+r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [equal,←Nat.add_assoc,←Nat.add_assoc,next,next]
    exact local_step _ (ih (fun k l => e k (by omega))) (e _ (Nat.lt_succ_self r))

theorem heads (h : equal M x y u v) : pos M x u=pos M y v :=
  congrArg (fun z => z.2.1) h

theorem result (h : equal M x y u v)
    (vx : Verdict M x a) (vy : Verdict M y b)
    (stop : M.halted (run M x u)) : a=b := by
  have own : exactly M x a u := by
    obtain ⟨t,k⟩ := vx
    rcases le_total t u with l|l
    · exact still (show exactly M x a t from k) l
    · rw [after _ _ l stop] at k;exact k
  have state : (run M x u).state=(run M y v).state := congrArg Prod.fst h
  have out : (run M x u).output=(run M y v).output := congrArg (fun z => z.2.2.2) h
  exact unique (x:=y) (a:=a) ⟨v,state.symm.trans own.1,by rw [←out];exact own.2⟩ vy

theorem walk (M : TM n) (x : Bits) (u r : ℕ) :
    pos M x (u+r)≤pos M x u+r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [←Nat.add_assoc]
    exact (head_step _ _ _).trans (Nat.succ_le_succ ih)

theorem reverse_step (M : TM n) (x : Bits) (u : ℕ) :
    pos M x u≤pos M x (u+1)+1 := by
  have aux (t : Tape) (d : Dir3) : t.head≤(t.move d).head+1 := by
    cases d <;> simp only [Tape.move] <;> omega
  unfold pos
  rw [next,tick,TM.step]
  split
  · exact Nat.le_succ _
  · exact aux _ _

theorem retreat (le : i≤u) (M : TM n) (x : Bits) :
    pos M x i+(i:ℕ)≤pos M x u+u := by
  induction u, le using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    have e := reverse_step M x u
    omega

theorem outside (x : Bits) (i : ℕ) (gt : x.length < i) : tape x i=Γ.blank := by
  cases i with
  | zero => omega
  | succ i =>
    rw [tape,Tape.init_cells_succ,List.getElem?_map,List.getElem?_eq_none (by omega)];rfl

def newRead (M : TM n) (x y : Bits) (u v p k : ℕ) :=
  follows M x y u v k ∧ equal M x y (u+k) (v+k) ∧
  pos M x (u+k)=pos M y (v+k) ∧ p≤pos M x (u+k) ∧ pos M x (u+k)≤x.length ∧
  read M x (u+k)≠read M y (v+k) ∧
  M.step (run M x (u+k))=some (run M x (u+k+1)) ∧
  M.step (run M y (v+k))=some (run M y (v+k+1))

theorem required (len : y.length=x.length) (pre : agrees x y p)
    (h : equal M x y u v) (vx : Verdict M x a) (vy : Verdict M y b) (d : a≠b)
    (stop : M.halted (run M x (u+r))) :
    (∃ k<r, newRead M x y u v p k) ∧ p<pos M x u+r := by
  have failure : ∃ k, k<r ∧ read M x (u+k)≠read M y (v+k) := by
    by_contra! none
    exact d (result (advance h (show follows M x y u v r from none)) vx vy stop)
  let k := Nat.find failure
  obtain ⟨lt,ne⟩ := Nat.find_spec failure
  change k<r at lt
  change read M x (u+k)≠read M y (v+k) at ne
  have a0 : follows M x y u v k := by
    intro t l
    exact Classical.byContradiction fun diff => Nat.find_min failure l ⟨l.trans lt,diff⟩
  have e := advance h a0
  have q := heads e
  have cell : tape x (pos M x (u+k))≠tape y (pos M x (u+k)) := by
    rwa [read_at,read_at,←q] at ne
  have low : p≤pos M x (u+k) := le_of_not_gt fun lo => cell (pre _ lo)
  have hi : pos M x (u+k)≤x.length := by
    by_contra! large
    exact cell ((outside _ _ large).trans (outside _ _ (len.trans_lt large)).symm)
  have go : ¬M.halted (run M x (u+k)) := fun z => d (result e vx vy z)
  have go' : ¬M.halted (run M y (v+k)) :=
    fun z => d.symm (result (x:=y) (y:=x) (u:=v+k) (v:=u+k) (Eq.symm e) vy vx z)
  have cost := walk M x u k
  exact ⟨⟨k,lt,a0,e,q,low,hi,ne,(on_time _ _ _ go).2.1,(on_time _ _ _ go').2.1⟩,by omega⟩

theorem excursion (hit : arrival M x p i) (le : i≤u)
    (len : y.length=x.length) (pre : agrees x y p)
    (h : equal M x y u v) (vx : Verdict M x a) (vy : Verdict M y b) (d : a≠b)
    (stop : M.halted (run M x (u+r))) :
    i+2*(p-pos M x u)<u+r := by
  have go := (required len pre h vx vy d stop).2
  have back := retreat le M x
  rw [hit.1] at back
  by_cases early : pos M x u≤p
  · omega
  · obtain ⟨k,l,_⟩ := (required len pre h vx vy d stop).1
    omega

end
end Elevator.Third.Rejoin
#print axioms Elevator.Third.Rejoin.required
#print axioms Elevator.Third.Rejoin.excursion
