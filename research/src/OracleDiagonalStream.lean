import OraclePattern

/-! A self-contained category argument on Cantor space. The streams
with infinitely many true bits do not form a countable union of
closed sets. This also rules out any everywhere convergent sequence
of continuous Boolean tests for eventual silence. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Filter Topology

def infiniteOn := {a : Stream | ¬finiteOn a}

structure Stub where
  word : Stream
  stop : ℕ
  quiet : ∀ n, stop≤n → word n=false

def zeroStub : Stub := ⟨fun _ => false,0,fun _ _ => rfl⟩
structure longer (s t : Stub) : Prop where
  size : s.stop<t.stop
  prefixEq : agree s.stop s.word t.word
  found : ∃ n, s.stop≤n ∧ n<t.stop ∧ t.word n=true

theorem avoid {C : Set Stream} (h : IsClosed C) (f : C⊆infiniteOn) (s : Stub) :
    ∃ t : Stub, longer s t ∧ ¬admits C t.word t.stop := by
  have n : s.word∉C := fun e => f e ⟨s.stop,s.quiet⟩
  have k : ¬∀ m, admits C s.word m := fun v => n (prefix_limit s.word h v)
  push Not at k
  obtain ⟨m,p⟩ := k
  let d := max m s.stop
  let t : Stub := ⟨fun i => if i=d then true else s.word i,d+1,by
    intro j u
    rw [ite_eq_right (by omega : j≠d)]
    exact s.quiet j (by unfold d at u;omega)⟩
  have a : agree d s.word t.word :=
    fun i l => (ite_eq_right l.ne).symm
  refine ⟨t,⟨Nat.lt_succ_of_le (le_max_right _ _),
    fun i r => a i (r.trans_le (le_max_right _ _)),⟨d,le_max_right _ _,Nat.lt_succ_self d,
      ite_eq_left rfl⟩⟩,?_⟩
  rintro ⟨y,v,u⟩
  refine p ⟨y,v,fun i r => (a i (r.trans_le (le_max_left _ _))).trans (u i ?_)⟩
  exact (r.trans_le (le_max_left _ _)).trans (Nat.lt_succ_self _)

theorem never_closed_union : ¬unionClosed infiniteOn := by
  rintro ⟨C,c,h⟩
  have sub (i) : C i⊆infiniteOn := fun a v => (h a).mpr ⟨i,v⟩
  choose step ok using fun i => avoid (c i) (sub i)
  let P : ℕ → Stub := Nat.rec zeroStub step
  have grow (i) : longer (P i) (P (i+1)) := (ok i (P i)).1
  have m : Monotone (fun i => (P i).stop) :=
    monotone_nat_of_le_succ fun i => (grow i).size.le
  have huge (i) : i≤(P i).stop := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i u => exact Nat.succ_le_of_lt (u.trans_lt (grow i).size)
  have eq {i j} (u : i≤j) : agree (P i).stop (P i).word (P j).word := by
    induction u with
    | refl => exact fun _ _ => rfl
    | @step j r e =>
      exact fun k v => (e k v).trans ((grow j).prefixEq k (v.trans_le (m r)))
  let a : Stream := fun k => (P (k+1)).word k
  have head (i) : agree (P i).stop (P i).word a := by
    intro k u
    rcases le_total i (k+1) with l|l
    · exact eq l k u
    exact (eq l k (lt_of_lt_of_le (Nat.lt_succ_self k) (huge _))).symm
  have infOn : a∈infiniteOn := by
    rintro ⟨k,t⟩
    obtain ⟨i,g,u,v⟩ := (grow k).found
    exact Bool.false_ne_true ((t i ((huge k).trans g)).symm.trans
      (((head (k+1) i u).symm).trans v))
  obtain ⟨i,r⟩ := (h a).mp infOn
  exact (ok i (P i)).2 ⟨a,r,head (i+1)⟩

theorem no_limit (f : ℕ → Stream → Bool) (c : ∀ i, Continuous (f i)) :
    ¬∀ a, ∃ m, ∀ n, m≤n → (f n a=true ↔ finiteOn a) := by
  intro p
  let S : ℕ → Set Stream := fun m => ⋂ n, ⋂ (_ : m≤n), {a | f n a=false}
  have r (m) : IsClosed (S m) := isClosed_iInter fun n =>
    isClosed_iInter fun _ => isClosed_eq (c n) continuous_const
  apply never_closed_union
  refine ⟨S,r,fun a => ?_⟩
  simp only [S,Set.mem_iInter,Set.mem_ofPred_eq,infiniteOn]
  obtain ⟨m,t⟩ := p a
  constructor
  · intro h
    refine ⟨m,fun n v => ?_⟩
    exact Bool.eq_false_iff.mpr (mt (t n v).mp h)
  rintro ⟨k,v⟩ yes
  exact Bool.false_ne_true ((v (max k m) (le_max_left _ _)).symm.trans
    ((t _ (le_max_right k m)).mpr yes))

end
end KnotRoundTrip.Next.OracleControl
