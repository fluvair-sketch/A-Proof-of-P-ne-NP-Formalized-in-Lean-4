import OwnMotionTrace

/-! The maximal runs between exceptions. There is one line per
run and at most two newly written cells per exception. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant.Early (Span Calendar)
open scoped Classical
noncomputable section

structure Window where
  lo : ℕ
  hi : ℕ

def During (e : Window) (t : ℕ) := e.lo≤t ∧ t≤e.hi
def good (ok : ℕ → Prop) (n : ℕ) (e : Window) :=
  e.lo≤e.hi ∧ e.hi≤n ∧ ∀ t, e.lo≤t → t<e.hi → ok t
def splits (ok : ℕ → Prop) (n : ℕ) (E : List Window) :=
  (∀ e∈E, good ok n e) ∧ ∀ t≤n, ∃ e∈E, During e t

theorem partition (ok : ℕ → Prop) (n : ℕ) :
    ∃ E : List Window, splits ok n E ∧
      E.length=((Finset.range n).filter fun i => ¬ok i).card+1 := by
  suffices ∃ (l : ℕ) (L : List Window), l≤n ∧
      (∀ t, l≤t → t<n → ok t) ∧ (∀ e∈L, good ok n e) ∧
      (∀ t<l, ∃ e∈L, During e t) ∧ L.length=((Finset.range n).filter fun i => ¬ok i).card by
    obtain ⟨l,L,b,h,q,u,e⟩ := this
    refine ⟨⟨l,n⟩::L,⟨?_,?_⟩,by simp [e]⟩
    · intro r m
      rcases List.mem_cons.mp m with rfl | p
      · exact ⟨b,le_rfl,h⟩
      exact q r p
    intro t small
    rcases lt_or_ge t l with p|p
    · obtain ⟨r,m,a⟩ := u _ p
      exact ⟨r,List.mem_cons_of_mem _ m,a⟩
    exact ⟨_,List.mem_cons_self ..,p,small⟩
  induction n with
  | zero => exact ⟨0,[],by simp⟩
  | succ n ih =>
    obtain ⟨l,L,b,h,q,u,e⟩ := ih
    have grow (r) (m : r∈L) : good ok (n+1) r :=
      ⟨(q r m).1,(q r m).2.1.trans (Nat.le_succ _),(q r m).2.2⟩
    by_cases v : ok n
    · refine ⟨l,L,by omega,?_,grow,u,?_⟩
      · intro t a z
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ z) with rfl|lt
        · exact v
        exact h _ a lt
      simp [Finset.range_add_one,Finset.filter_insert,v,e]
    refine ⟨n+1,⟨l,n⟩::L,le_rfl,fun _ a z => (Nat.not_lt_of_ge a z).elim,?_,?_,?_⟩
    · intro r m
      rcases List.mem_cons.mp m with rfl|p
      · exact ⟨b,Nat.le_succ _,h⟩
      exact grow _ p
    · intro t t0
      rcases lt_or_ge t l with p|p
      · obtain ⟨r,m,a⟩ := u _ p
        exact ⟨r,List.mem_cons_of_mem _ m,a⟩
      exact ⟨_,List.mem_cons_self ..,p,Nat.le_of_lt_succ t0⟩
    rw [List.length_cons,e,Finset.range_add_one,Finset.filter_insert,ite_eq_left v,
      Finset.card_insert_of_notMem (by simp)]

variable {M : TM 1} {F : Model M} {c f : Cfg 1 M.Q} {T t R : ℕ}

def marked (c : Cfg 1 M.Q) :=
  c.input.StartInvariant ∧ (∀ i, (c.work i).StartInvariant) ∧ c.output.StartInvariant

def offset (d : Dir3) (s a t b : ℕ) :=
  match d with
  | .left => b+t=a+s
  | .right => b+s=t+a
  | .stay => b=a

def line (F : Model M) (s : ℕ) (a : Meta M.Q) (t : ℕ) (b : Meta M.Q) :=
  F.color b.state=F.predict^[t-s] (F.color a.state) ∧
    b.inputHead=a.inputHead ∧ b.outHead=a.outHead ∧
    offset (F.dir a.state) s a.workHead t b.workHead

theorem regular_step (p : M.reachesIn T c f) (init : marked (M:=M) c)
    (short : t<T) (h : calm F (frame M c t)) :
    let a := ctrl M c t
    let b := ctrl M c (t+1)
    F.color b.state=F.predict (F.color a.state) ∧ F.dir b.state=F.dir a.state ∧
    b.inputHead=a.inputHead ∧ b.outHead=a.outHead ∧
    b.workHead=moveIndex a.workHead (F.dir a.state) ∧
    0<a.workHead ∧ data M c (t+1)=data M c t := by
  let z := frame M c t
  have w := (reachesIn_startInvariant (path p short.le) init.1 init.2.1 init.2.2).2.1 0
  have non : 0<(z.work 0).head := by
    by_contra! b
    apply h.1
    change (z.work 0).cells (z.work 0).head=Γ.start
    rw [Nat.eq_zero_of_le_zero b];exact w.1
  obtain ⟨_,_,a,b,i,m,o,wr,wo⟩ := h
  obtain ⟨_,header,letters⟩ := exactLocalStep (advance p short) rfl
  let d := M.δ z.state z.input.read (fun _ => (z.work 0).read) z.output.read
  change (viewMeta (frame M c (t+1))) =
    ⟨d.1,moveIndex z.input.head d.2.2.2.1,moveIndex (z.work 0).head (d.2.2.2.2.1 0),
      moveIndex z.output.head d.2.2.2.2.2⟩ at header
  change d.2.2.2.1=Dir3.stay at i
  change d.2.2.2.2.1 0=F.dir z.state at m
  change d.2.2.2.2.2=Dir3.stay at o
  rw [i,m,o] at header
  dsimp only [ctrl]
  rw [header]
  refine ⟨a,b,rfl,rfl,rfl,non,?_⟩
  funext v
  unfold data
  rw [letters]
  cases v with
  | work j =>
    rw [nextCell]
    split
    · rename_i x
      rw [x.2];exact wr
    rfl
  | out j =>
    rw [nextCell]
    split
    · rename_i x
      rw [x.2];exact wo
    rfl

theorem segment (p : M.reachesIn T c f) (init : marked (M:=M) c)
    {e : Window} (valid : good (fun j => calm F (frame M c j)) T e)
    (now : During e t) :
    line F e.lo (ctrl M c e.lo) t (ctrl M c t) ∧
      F.dir (ctrl M c t).state=F.dir (ctrl M c e.lo).state := by
  obtain ⟨l,r⟩ := now
  induction t, l using Nat.le_induction with
  | base =>
    simp only [line,Nat.sub_self,Function.iterate_zero_apply,true_and]
    cases F.dir (ctrl M c e.lo).state <;> simp [offset,Nat.add_comm]
  | succ j l ih =>
    obtain ⟨⟨a,b,d,e'⟩,h⟩ := ih (by omega)
    obtain ⟨next,dir,ih,oh,work,pos,_⟩ :=
      regular_step p init (r.trans valid.2.1) (valid.2.2 _ l r)
    refine ⟨⟨?_,ih.trans b,oh.trans d,?_⟩,dir.trans h⟩
    · rw [next,a,show j+1-e.lo=(j-e.lo)+1 by omega,Function.iterate_succ_apply']
    rw [work,h]
    cases dir : F.dir (ctrl M c e.lo).state <;> rw [dir] at e' <;>
      simp only [moveIndex,offset] at * <;> omega

theorem calendar (F : Model M) (p : M.reachesIn T c f) (init : marked (M:=M) c) (R : ℕ) :
    ∃ E : List Span, Calendar T (watch R) (data M c) E ∧
      E.length≤2*(R+1)+2*changes F c T := by
  let S := (Finset.range T).filter fun t => ¬calm F (frame M c t)
  have few (t) (u : t<T) :
      ((watch R).filter fun a => data M c (t+1) a≠data M c t a).card≤2 := by
    let q := ctrl M c t
    have s : ((watch R).filter fun a => data M c (t+1) a≠data M c t a) ⊆
        {Writable.work q.workHead,Writable.out q.outHead} := by
      intro a m
      have h := (Finset.mem_filter.mp m).2
      rw [(true_step p u).2] at h
      simp only [Finset.mem_insert,Finset.mem_singleton]
      cases a with
      | work i =>
        rw [nextCell] at h
        split at h
        · rename_i g
          exact .inl (congrArg Writable.work g.2)
        exact (h rfl).elim
      | out i =>
        rw [nextCell] at h
        split at h
        · rename_i g
          exact .inr (congrArg Writable.out g.2)
        exact (h rfl).elim
    apply (Finset.card_le_card s).trans
    exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  have still (t) (u : t<T) (no : t∉S) : data M c (t+1)=data M c t :=
    (regular_step (F:=F) p init u (Classical.byContradiction fun g =>
      no (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u,g⟩))).2.2.2.2.2.2
  obtain ⟨E,cov,h⟩ := Changes.counted _ _ _ S few still
  exact ⟨E,cov,h.trans (Nat.add_le_add (watch_size R) le_rfl)⟩

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.partition
#print axioms CoastlineQ.Own.Motion.regular_step
#print axioms CoastlineQ.Own.Motion.segment
#print axioms CoastlineQ.Own.Motion.calendar
