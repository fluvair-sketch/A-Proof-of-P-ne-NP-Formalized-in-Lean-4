import QuartetWalk
import KnotBraid

/-! One transposition in each adjacent pair of branches is unavoidable at local cost zero. The statement concerns the return map on two genuine row labels. Its braid lifts are not canonical. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open KnotRoundTrip
variable {F : Family} {p : Key} {e : Bool}
def changes (F : Family) (j : ℕ) (q : Key) := passage F j q false true
theorem detected (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (k : parity F e) (p : Key) : changes F j p ↔ twist e p=true := by
  rw [changes,transport g h l k]
  exact (by decide : ∀ x : Bool, true=(false ^^ x) ↔ x=true) _
theorem one_at (g : j<Tandem.span z) (h : optimal z F j) (a b : Bool) :
    ∃! t : Bool, changes F j (a,b,t) := by
  obtain ⟨e,r,_⟩ := centre_forced g h
  have u := (optimal_iff.mp h).2
  simp only [detected g h.1 u r]
  refine ⟨a ^^ b ^^ e,?_,?_⟩
  · exact (by decide : ∀ u v w : Bool, twist u (v,w,v ^^ w ^^ u)=true) e a b
  exact (by decide : ∀ u v w r : Bool, twist u (v,w,r)=true → r=(v ^^ w ^^ u)) e a b
theorem switches (g : j<Tandem.span z) (a b d : Bool) :
    changes (records false) j (a,b,d) ↔ ¬changes (records true) j (a,b,d) := by
  rw [detected g (local_records ..) (free false j) (prescribed false),
    detected g (local_records ..) (free true j) (prescribed true)]
  simp [twist]
theorem unbroken (g : j<Tandem.span z) (h : optimal z F j) (a b : Bool) :
    ∀ x y : Bool, (∃ r : Bool, passage F j (a,b,false) x r ∧
      passage F j (a,b,true) r y) ↔ y=(!x) := by
  obtain ⟨e,r,_⟩ := centre_forced g h
  have l := (optimal_iff.mp h).2
  intro x y
  simp only [transport g h.1 l r]
  exact (by decide : ∀ e a b x y : Bool,
    (∃ u : Bool, u=(x ^^ twist e (a,b,false)) ∧ y=(u ^^ twist e (a,b,true))) ↔
    y=(!x)) e a b x y

def lifts (F : Family) (j : ℕ) (p : Key) (n : ℤ) :=
  ∀ x y : Bool, passage F j p x y ↔ y=(x ^^ decide (n%2=1))
theorem exponent (g : j<Tandem.span z) (h : optimal z F j)
    (v : parity F e) (p : Key) (n : ℤ) : lifts F j p n ↔ B2.lifts (twist e p) n := by
  simp only [lifts,transport g h.1 (optimal_iff.mp h).2 v]
  generalize twist e p = b
  unfold B2.lifts
  have a : n%2=0 ∨ n%2=1 := by omega
  rcases a with r|r <;> cases b <;> simp [r]

theorem options (g : j<Tandem.span z) (h : optimal z F j) (a b : Bool) :
    ∃ t, changes F j (a,b,t) ∧
      (∀ n : ℤ, lifts F j (a,b,t) n ↔ ∃ k : ℤ, n=1+2*k) ∧
      (∀ n : ℤ, lifts F j (a,b,!t) n ↔ ∃ k : ℤ, n=2*k) ∧
      (∀ k : ℤ, ∃ r s, lifts F j (a,b,t) r ∧ lifts F j (a,b,t) s ∧ B2.links (r+s) k) := by
  obtain ⟨e,r,_⟩ := centre_forced g h
  obtain ⟨t,d,u⟩ := one_at g h a b
  have c := (detected g h.1 (optimal_iff.mp h).2 r _).mp d
  have w : twist e (a,b,!t)=false := by
    apply Bool.eq_false_iff.mpr
    intro z
    have q := u _ ((detected g h.1 (optimal_iff.mp h).2 r _).mpr z)
    cases t <;> contradiction
  refine ⟨t,d,fun n => ?_,fun n => ?_,fun k => ?_⟩
  · rw [exponent g h r,c,B2.fibre];simp
  · rw [exponent g h r,w,B2.fibre];simp
  obtain ⟨i,m,p,q,l⟩ := B2.free_link true k
  exact ⟨i,m,(exponent g h r ..).mpr (by rw [c];exact p),
    (exponent g h r ..).mpr (by rw [c];exact q),l⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet
