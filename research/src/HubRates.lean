import HubRules
import P2Bridge

/-! On a positive middle board the same address is the maximum on
the left and a genuine strictly smaller candidate on the right. Both
directions and the central answer are chosen without an old board. -/
namespace KnotRoundTrip.Next.Hub
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Thread (Public Built best ports marks allowed)
open Plain (price sound)
open Register (Gate)
open scoped Classical
noncomputable section
variable {L : Language} {m : W} {g : W → W} {D : Gate}

theorem must (b : ∀ x, Built x (g x)) (s : Center.safe g (paths L) D)
    (h : m∈L) (i : Bool) : D m (addr m i)=true :=
  (Center.replies b).mp s _ _ ⟨_,arm _ _ i,actual h i⟩

theorem paid_set (h : m∈L) (i : Bool) :
    marks (board L m i) (common L m)={addr m false,addr m true} := by
  ext a
  rw [marks,mem_filter,mem_insert,mem_singleton,common,Bool.or_eq_true_iff,
    separate,separate,decide_eq_true_iff,decide_eq_true_iff,win,win,ite_eq_left h,ite_eq_left h]
  apply and_iff_right_of_imp
  rintro (rfl|rfl) <;> exact allowed.mpr ((length_addr _ _).trans (spans _ _ _).symm)

theorem raw_price (b : ∀ x, Built x (g x)) (h : m∈L) (i : Bool) :
    Center.cost g (common L) m (board L m i)=3 := by
  have t := (Center.charge b (reliable b L) (arm L m i)).1
  rw [paid_set h,card_pair (distinct _)] at t
  omega

theorem shared_min (b : ∀ x, Built x (g x)) (s : Center.safe g (paths L) D) (h : m∈L)
    (i : Bool) : 3≤Center.cost g D m (board L m i) ∧
      Center.observed g (common L) m (board L m i)≤Center.observed g D m (board L m i) := by
  have v := (Center.minimum b (arm L m i)).2.2 D s
  rw [←unique L,raw_price b h i] at v
  exact v

theorem filtered_set (h : m∈L) (i : Bool) :
    Reverse.firstSet (Center.atCenter (common L) m) (board L m i)=
      if i then {addr m false,addr m true} else {addr m false} := by
  have e : Reverse.firstSet (Center.atCenter (common L) m) (board L m i)=
      (marks (board L m i) (common L m)).filter (Thread.candidate (board L m i)) := by
    ext a
    simp only [Reverse.firstSet,marks,mem_filter,Reverse.selected,Center.atCenter,and_assoc]
  rw [e,paid_set h]
  have t := in_middle h
  cases i
  · rw [Finset.filter_insert,ite_eq_left t.2.1]
    have empty : ({addr m true}:Finset W).filter (Thread.candidate (board L m false))=∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro a ha
      obtain ⟨p,q⟩ := mem_filter.mp ha
      rw [mem_singleton.mp p] at q
      exact t.2.2.2.2 q
    rw [empty];rfl
  simp [t.2.2.1,t.2.2.2.1]

theorem sharp (b : ∀ x, Built x (g x)) (h : m∈L) :
    Center.observed g (common L) m (board L m false)=1 ∧
    Center.observed g (common L) m (board L m true)=3 := by
  have p (i : Bool) := (Center.charge b (reliable b L) (arm L m i)).2
  have left := p false
  have right := p true
  rw [filtered_set h,ite_eq_right (by decide),card_singleton] at left
  rw [filtered_set h,ite_eq_left rfl,card_pair (distinct m)] at right
  omega

theorem unavoidable (b : ∀ x, Built x (g x)) (s : Center.safe g (paths L) D) (h : m∈L) :
    let x := board L m true
    let A := Center.atCenter D m
    Reverse.Second g A x (addr m false) (addr m true) := by
  let x := board L m true
  let A := Center.atCenter D m
  have safe : sound x (g x) (A x) := s _ _ (arm _ _ _)
  have hi : best x (addr m true) := actual h true
  have lo : Thread.candidate x (addr m false) := (in_middle h).2.2.1
  have lt := (in_middle h).1
  have both (i : Bool) : Reverse.selected A x (addr m i) := by
    refine ⟨must b s h i,?_⟩
    cases i
    · exact lo
    exact hi.1
  have detail (s : Bool) :
      addr m s≠Register.origin x ∧ Sign.normal x (addr m s) ∧
      ThreeSAT.Witness x (Shores.payload (addr m s)) := by
    have c := (both s).2
    have r : addr m s≠Register.origin x := by
      intro e
      have tag : Shores.side (addr m s)=true := rfl
      rw [e,Register.origin,Shores.repeated_side] at tag;contradiction
    refine ⟨r,⟨c,.inr ?_⟩,(c.2.resolve_left r).2⟩
    rw [c.1,addr,Shape.decoded,spans]
  have real := (Positive.packed x (addr m false) (addr m true)).mpr ⟨lo.1,hi.1,lt.le⟩
  have tag := (Positive.mandatory real).2.2.2.mpr
    (show addr m false<pairFst (Positive.pack (addr m false) (addr m true)) by
      rw [(Positive.code _ _).1];exact lt)
  have hit : Reverse.returned A x (addr m false) := ⟨_,⟨both false,real⟩,tag⟩
  have local' := Reverse.exactly (b x) safe hi
  have cost := (Reverse.amounts (b x) safe).2.2.1.mpr ⟨_,hit⟩
  exact ⟨hi,lt,detail false,detail true,⟨(Reverse.first _ _ _).2.1.mp (both false),
    (Reverse.first _ _ _).2.1.mp (both true)⟩,⟨⟨both false,real⟩,tag⟩,
    (Reverse.obligatory (b x) safe).mpr hi,⟨local'.2.1,local'.2.2.1⟩,
    ⟨(Reverse.read_before (b x) safe).mpr hit,(Reverse.read_after _ _ _ _).mpr (both false)⟩,
    cost,cost.trans (Reverse.no_more (b x) _),
    fun j => (Reverse.detect (b x) safe j).1.mpr ⟨_,hit⟩⟩

end
end KnotRoundTrip.Next.Hub
