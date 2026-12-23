import DLength
import DMatch
import LIndex

/-! An actual, predetermined, nonzero canonical positive candidate on
every one of these inputs. It is highest just on the equality diagonal.
The two data halves are parts of the formula, not oracle answers. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best Public Built)
open Plain (sound price discarded)
open Register (Gate)
open JointLink (linked Y)
open Guard (start)
open scoped Classical
noncomputable section
variable {k : ℕ} {u v : Data k} {g : W → W} {D : Gate}

theorem plan_ok {a : TotalAssignment} (h : CNF.evalTotal a (formula u v)=true) :
    ThreeSAT.Witness (source u v) (Assignment.ofFn ((source u v).length+1) a) := by
  let w := Assignment.ofFn ((source u v).length+1) a
  refine ⟨⟨_,rfl,(Assignment.ofFn_length _ _).le,?_⟩,(blank u v).2⟩
  rw [← CNF.evalTotal_get_internal]
  refine Eq.trans (b:=CNF.evalTotal a (formula u v)) ?_ h
  apply CNF.evalTotal_eq_of_agree_internal
  intro c l m p
  apply Assignment.ofFn_get
  rw [dimension]
  exact Nat.lt_succ_of_le ((all_small u v _ l _ p).trans (gap k).2.1)

theorem switch (u v : Data k) : Guard.first (source u v) ↔ u≠v := by
  rw [← possible]
  constructor
  · rintro ⟨w,⟨⟨φ,e,_,t⟩,_⟩,on'⟩
    have r : formula u v=φ := CNF.encode_injective e
    subst φ
    exact ⟨Assignment.get w,on',t⟩
  rintro ⟨a,h,t⟩
  exact ⟨_,plan_ok t,(Assignment.ofFn_get _ (Nat.succ_pos _)).trans h⟩

theorem offered (u v : Data k) :
    candidate (source u v) (start (source u v)) ∧
    Sign.normal (source u v) (start (source u v)) := by
  have t := Shape.accepted (blank u v)
  exact ⟨t,t,.inr (by rw [show (start (source u v)).length=Shores.span (source u v) from t.1,
    start,Shape.decoded])⟩

theorem test (u v : Data k) : best (source u v) (start (source u v)) ↔ u=v := by
  constructor
  · intro a
    by_contra ne
    obtain ⟨w,t,h⟩ := (switch u v).mpr ne
    exact not_lt_of_ge (a.2 _ (Shape.accepted t)) (Guard.higher t h)
  rintro rfl
  exact ⟨(offered _ _).1,fun _ p => Guard.lower (mt (switch u u).mp (fun ne => ne rfl)) p⟩

theorem refuse (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x)) (u : Data k) :
    D (source u u) (start (source u u))=true :=
  Plain.says_no (b _) ((Thread.missing (b _) _).mpr ((test _ _).mpr rfl)) _ (s _)

def trace (g : W → W) (D : Gate) (u v : Data k) :=
  let x := source u v
  u≠v ∧ ThreeSAT.Witness x [] ∧ candidate x (start x) ∧
    start x∈discarded x (g x) (D x) ∧
    start x∈TwistWord.surplus x (g x) D ∧
    3≤price x (g x) (D x) ∧ 16≤linked Y x (g x) (D x) ∧
    6≤JointLink.span x (g x) (D x) 0 ∧
    (∀ j, JointLink.travel JointLink.x0 JointLink.y0 j x (g x) (D x)≠1) ∧
    ∀ i, TwistWord.gain x (g x) D i≠0

theorem hit (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    (ne : u≠v) (t : D (source u v) (start (source u v))=true) : trace g D u v := by
  let x := source u v
  have m := (offered u v).1
  have z := Thread.allowed.mpr m.1
  have n := mt (test u v).mp ne
  have l := ((b x).2.2 _ (((b x).2.1 _).mpr m.1)).mpr n
  have bad : start x∈discarded x (g x) (D x) := Finset.mem_filter.mpr ⟨z,t,l⟩
  have j : start x∈TwistWord.surplus x (g x) D :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨z,Guard.distinct _,(offered _ _).2,t⟩,l⟩
  have a := Finset.card_pos.mpr (show (discarded x (g x) (D x)).Nonempty from ⟨_,bad⟩)
  have h : 3≤price x (g x) (D x) := by rw [Plain.amount (b x)];omega
  refine ⟨ne,blank u v,m,bad,j,h,?_,?_,fun r =>
    (JointLink.three (b x) (s x) r).1.mpr h,fun i => ?_⟩
  · have e := (JointLink.connection (b x) (s x) Y).1
    change linked Y x (g x) (D x)=(((price x (g x) (D x):ℤ)-1)*(-2))^2 at e
    change 16≤linked Y x (g x) (D x)
    rw [e]
    have r : (3:ℤ)≤price x (g x) (D x) := by exact_mod_cast h
    nlinarith
  · have e := (JointLink.three (b x) (s x) 0).2.1
    change 6≤JointLink.span x (g x) (D x) 0
    omega
  have sat := (ThreeSAT.mem_language_iff_witness x).mpr ⟨[],blank u v⟩
  have e := (TwistWord.exact (b x) (s x) sat i).2.2.2.2.2.2
  exact mt e.mp (Finset.nonempty_iff_ne_empty.mp ⟨_,j⟩)

end
end KnotRoundTrip.Next.Inside
