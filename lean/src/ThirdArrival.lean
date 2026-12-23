import ThirdRun

/-! First contact across two or more inputs. The arriving transition
is forced by output correctness on just one conflicting pair. Every
other word agreeing on the same prefix inherits its whole past. -/
namespace Elevator.Third
open Complexity
open scoped Classical
noncomputable section
variable {n j k m : ℕ} {M : TM n} {x y : Bits} {a b : Bool}

def agrees (x y : Bits) (m : ℕ) := ∀ i<m, tape x i=tape y i
def arrival (M : TM n) (x : Bits) (m j : ℕ) :=
  pos M x j=m ∧ ∀ i<j, pos M x i<m
def exactly (M : TM n) (x : Bits) (b : Bool) (t : ℕ) :=
  M.halted (run M x t) ∧ (run M x t).output.cells 1=Γ.ofBool b

theorem still (atTime : exactly M x a j) (le : j≤k) : exactly M x a k := by
  rw [exactly,after M x le atTime.1]
  exact atTime

theorem unique (va : Verdict M x a) (vb : Verdict M x b) : a=b := by
  obtain ⟨i,ha⟩ := va
  obtain ⟨l,hb⟩ := vb
  have ea := still (show exactly M x a i from ha) (le_max_left i l)
  have eb := still (show exactly M x b l from hb) (le_max_right i l)
  have eq := ea.2.symm.trans eb.2
  cases a <;> cases b <;> first | rfl | contradiction

theorem transfer (e : samePast M x y j) (p : exactly M x b j) : exactly M y b j := by
  have h := local_eq M e
  have s : (run M x j).state=(run M y j).state := congrArg Prod.fst h
  have o : (run M x j).output=(run M y j).output := congrArg (fun v => v.2.2.2) h
  exact ⟨s.symm.trans p.1,by rw [←o];exact p.2⟩

theorem needs_more (e : samePast M x y j) (vx : Verdict M x a) (vy : Verdict M y b)
    (d : a≠b) : ¬M.halted (run M x j) := by
  intro halt
  have p : exactly M x a j := by
    obtain ⟨t,q⟩ := vx
    rcases le_total t j with l|l
    · exact still (show exactly M x a t from q) l
    · rw [after M x l halt] at q
      exact q
  exact d (unique (x:=y) (a:=a) ⟨j,transfer e p⟩ vy)

theorem extend (e : samePast M x y j) (r : read M x j=read M y j) :
    samePast M x y (j+1) := by
  intro i lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l|rfl
  · exact e _ l
  · exact r

theorem shared (p : agrees x y m) (h : ∀ i<j, pos M x i<m) :
    samePast M x y j := by
  induction j with
  | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
  | succ j ih =>
    have e := ih (fun i l => h _ (by omega))
    apply extend e
    rw [read_at,read_at,←pos_eq M e]
    exact p _ (h _ (by omega))

theorem same_arrival (e : arrival M x m j) (p : agrees x y m) :
    samePast M x y j ∧ arrival M y m j := by
  have s := shared p e.2
  refine ⟨s,(pos_eq M s).symm.trans e.1,fun i l => ?_⟩
  rw [←pos_eq M (before M s l.le)]
  exact e.2 i l

theorem once (p : arrival M x m j) (q : arrival M x m k) : j=k := by
  rcases lt_trichotomy j k with lt|eq|lt
  · exact (ne_of_lt (q.2 _ lt) p.1).elim
  · exact eq
  · exact (ne_of_lt (p.2 _ lt) q.1).elim

theorem forced (posM : 0<m) (p : agrees x y m) (vx : Verdict M x a)
    (vy : Verdict M y b) (d : a≠b) :
    ∃! j, arrival M x m j := by
  have ex : ∃ j, m ≤ pos M x j := by
    by_contra! lo
    obtain ⟨j,h,c⟩ := vx
    exact needs_more (shared p (fun i _ => lo i)) ⟨j,h,c⟩ vy d h
  let j := Nat.find ex
  have atLeast : m≤pos M x j := Nat.find_spec ex
  have small (i) (lt : i<j) : pos M x i<m := lt_of_not_ge (Nat.find_min ex lt)
  have top : pos M x j≤m := by
    cases e : j with
    | zero => exact posM.le
    | succ r =>
      have s := small r (by omega)
      exact (head_step M x r).trans (Nat.succ_le_of_lt s)
  have h : arrival M x m j := ⟨Nat.le_antisymm top atLeast,small⟩
  exact ⟨j,h,fun _ q => once q h⟩

theorem one_step (m : ℕ) (e : arrival M x m j) (p : agrees x y m) :
    samePast M x y (j+1) ↔ tape x m=tape y m := by
  obtain ⟨h,g⟩ := same_arrival e p
  have u := read_at M x j
  have v := read_at M y j
  rw [e.1] at u
  rw [g.1] at v
  exact ⟨fun q => u.symm.trans ((q j (Nat.lt_succ_self _)).trans v),
    fun r => extend h (u.trans (r.trans v.symm))⟩

theorem time_gap {r t : ℕ} (p : arrival M x m j) (q : arrival M x r t) (h : m<r) :
    j+(r-m)≤t := by
  have le : j≤t := le_of_not_gt fun lt => (not_lt_of_ge (h.le.trans_eq q.1.symm : m≤pos M x t)) (p.2 t lt)
  have walk (i : ℕ) (step : j ≤ i) : pos M x i≤m+(i-j) := by
    induction i,step using Nat.le_induction with
    | base => simp [p.1]
    | succ i lower ih =>
      have a := head_step M x i
      omega
  have z := walk _ le
  rw [q.1] at z
  omega

end
end Elevator.Third
#print axioms Elevator.Third.forced
#print axioms Elevator.Third.one_step
#print axioms Elevator.Third.time_gap
