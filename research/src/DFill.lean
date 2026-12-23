import DBound

/-! Describe all the possibilities for the *maximum*, not just
one solution. The public terminal sentinel forces every true control
assignment to read all eight blocks of data and chain flags. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best)
open Guard (start)
open scoped Classical
noncomputable section
variable {k i j l x n : ℕ} {u v : Data k}

theorem match_segment {a b : TotalAssignment} {p : ℕ}
    (r : Selects a p n i) (s : Selects b p n i)
    (lo : p < x) (hi : x≤p+2*n) : a x=b x := by
  by_cases even : (x-p)%2=0
  · let t := (x-p)/2
    have h : t≤n := by unfold t;omega
    have y : x=flag p t := by unfold flag t;split <;> omega
    rw [y];exact Bool.eq_iff_iff.mpr ((r.prior t h).trans (s.prior t h).symm)
  let t := (x-p)/2
  have h : t < n := by unfold t;omega
  have y : x=slot p t := by unfold slot t;omega
  rw [y];exact Bool.eq_iff_iff.mpr ((r.exact t h).trans (s.exact t h).symm)

theorem agrees {a : TotalAssignment} {i j : Fin k} {l : Fin (2*k)}
    (h : Vector a i j l) (x : ℕ) (le : x≤last k) :
    a x=plan k i.val j.val l.val x := by
  have t := chart i j l
  rcases Nat.eq_zero_or_pos x with e|p
  · rw [e,h.start,t.start]
  by_cases s : x≤2*k
  · exact match_segment h.row t.row p (by omega)
  by_cases r : x≤4*k
  · exact match_segment h.col t.col (by omega) (by omega)
  rcases le.eq_or_lt with e|g
  · rw [e,h.stop,t.stop]
  unfold last at g
  exact match_segment h.tag t.tag (by omega) (by omega)

def profile (k i j l : ℕ) : Fan.Block (last k+1) :=
  fun x => plan k i j l x.val

def trial (x : W) (k i j l : ℕ) :=
  Shape.encode (Shores.span x) (Fan.fill (profile k i j l) (x.length-last k))

theorem fits (u v : Data k) : last k≤(source u v).length := by
  rw [dimension];exact (gap k).2.1

theorem expand {w : W} (h : ThreeSAT.Witness (source u v) w)
    (on' : Assignment.get w 0=true) :
    ∃ (i j : Fin k) (l : Fin (2*k)),
    let f := profile k i.val j.val l.val
    let x := source u v
    last k+1 ≤ w.length ∧ Fan.dominates f w ∧
      candidate x (trial x k i.val j.val l.val) := by
  obtain ⟨⟨φ,e,len,s⟩,_⟩ := h
  have a : formula u v=φ := CNF.encode_injective e
  subst φ
  have orig : CNF.evalTotal (Assignment.get w) (formula u v)=true := s
  obtain ⟨i,j,l,t⟩ := structure_high orig on'
  let f := profile k i.val j.val l.val
  let x := source u v
  have same (r : ℕ) (z : r≤last k) : Assignment.get w r=plan k i.val j.val l.val r :=
    agrees t _ z
  have wsize : last k+1 ≤ w.length := by
    by_contra! lo
    have a := t.stop
    rw [Assignment.get,List.getElem?_eq_none (by omega : w.length≤last k)] at a
    contradiction
  have order : Fan.dominates f w := fun t _ e => (same t.val (Nat.le_of_lt_succ t.isLt)).symm.trans e
  have valid : ThreeSAT.Witness x (Fan.fill f (x.length-last k)) := by
    have fit : last k ≤ x.length := fits _ _
    refine ⟨⟨_,rfl,by rw [Fan.len_fill];omega,?_⟩,(blank u v).2⟩
    rw [←CNF.evalTotal_get_internal]
    refine (CNF.evalTotal_eq_of_agree_internal (formula u v) ?_).trans orig
    intro c m a z
    have eq := all_small u v c m a z
    exact (Fan.read_fill f _ ⟨a.var,Nat.lt_succ_of_le eq⟩).trans (same _ eq).symm
  exact ⟨i,j,l,wsize,order,Shape.accepted valid⟩

theorem guesses (u v : Data k) (w : W) (m : best (source u v) w) :
    w=start (source u v) ∨
      ∃ (i j : Fin k) (l : Fin (2*k)), w=trial (source u v) k i.val j.val l.val := by
  let x := source u v
  have st := (offered u v).1
  have eq : x.length+1=last k+1+(x.length-last k) := by
    have l : last k ≤ x.length := fits _ _
    omega
  have ok : x∈ThreeSAT.language := (ThreeSAT.mem_language_iff_witness _).mpr ⟨[],blank u v⟩
  have side := (Thread.answer m).1.mpr ok
  have lit : ThreeSAT.Witness x (Shores.payload w) := (Thread.answer m).2.mpr ok
  cases w with
  | nil => contradiction
  | cons c a =>
    change c=true at side;subst c
    have h : ThreeSAT.Witness (source u v) (pairFst a) := lit
    have n := ThreeSAT.witness_length_le _ _ h
    have l : (true::a).length=Shores.span (source u v) := m.1.1
    rw [List.length_cons,Shores.span] at l
    by_cases on' : Assignment.get (pairFst a) 0=true
    · obtain ⟨i,j,b,r,hi,t⟩ := expand h on'
      right
      refine ⟨i,j,b,le_antisymm ?_ (m.2 _ t)⟩
      let f := profile k i.val j.val b.val
      have rep : trial x k i.val j.val b.val=Fan.column f (x.length-last k) := by
        rw [trial,Fan.column,← eq,Shores.span,
          show 2*x.length+6=2*(x.length+1)+4 by omega]
      change true::a≤trial x k i.val j.val b.val
      rw [rep,Fan.col_form]
      dsimp only [x] at eq ⊢
      exact Shape.prepend_le (Fan.upper_word _ _ _ (by omega) r (by omega) hi)
    left
    apply le_antisymm _ (m.2 _ st)
    apply Shape.prepend_le
    exact Peak.upper 0 (Shores.span (source u v)-3) a
      (by unfold Shores.span;omega) (Bool.eq_false_iff.mpr on')

end
end KnotRoundTrip.Next.Inside
