import FlatResult

/-! A residual exchange on a data column need not coincide with a failure on any of the tested control triangles. Both words use the same physical data column of the same copy. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Four Obs four hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

def port (j : ℕ) (p : Key) : Window := (0,gateH j p,data p 0)
theorem physical (u : j<Tandem.span z) (p : Key) : Quartet.fits z (port j p) := by
  obtain ⟨b,r,_⟩ := Quartet.intrinsic u p
  have h : data p 0<gateH j p := by unfold gateH data cell;omega
  simp only [Quartet.fits,Quartet.marks,port,Finset.forall_mem_insert,Finset.mem_singleton]
  grind
theorem plan_port (z : W) (j : ℕ) (p : Key) :
    scheme z (port j p)=solo 0 3 (label z p j) := by
  rw [scheme,port]
  dsimp only
  rw [kindH,kindData];rfl

def route (z : W) (p : Key) (j k : ℕ) (x y : Bool) :=
  ∃ s t u v : Four,
    table z (left j p) s 0=p.1 ∧ table z (left j p) s 1=x ∧
    table z (port j p) t 0=p.1 ∧
    table z (left j p) s (gateH j p)=table z (port j p) t (gateH j p) ∧
    table z (port k p) u 0=p.1 ∧
    table z (port j p) t (data p 0)=table z (port k p) u (data p 0) ∧
    table z (left k p) v 0=p.1 ∧
    table z (port k p) u (gateH k p)=table z (left k p) v (gateH k p) ∧
    table z (left k p) v 1=y
def slot (i : Four) := (ordinary 0 1 2 i).1

theorem front_left (z : W) (p : Key) (j : ℕ) (i : Four) :
    table z (left j p) i 0=(slot i).1 ∧ table z (left j p) i 1=(slot i).2.1 ∧
    table z (left j p) i (gateH j p)=decide (same2 (slot i) p) := by
  simp only [table,at_left,first_lamp,exact_H]
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem front_port (z : W) (p : Key) (j : ℕ) (i : Four) :
    table z (port j p) i 0=(slot i).1 ∧
    table z (port j p) i (gateH j p)=decide (same2 (slot i) p) ∧
    table z (port j p) i (data p 0)=((slot i).2.1 ^^ p.2.1 ^^ sign z j) := by
  simp only [table,plan_port,first_lamp,exact_H,data_value]
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩
theorem pair_slots : ∀ a b : Bool, ∃ s : Four, (slot s).1=a ∧ (slot s).2.1=b := by
  decide +kernel
theorem switch (z : W) (p : Key) (j k : ℕ) (x y : Bool) :
    route z p j k x y ↔ y=(x ^^ sign z j ^^ sign z k) := by
  have l (j i) := (front_left z p j i).1
  have l' (j i) := (front_left z p j i).2.1
  have h (j i) := (front_left z p j i).2.2
  have a (j i) := (front_port z p j i).1
  have g (j i) := (front_port z p j i).2.1
  have v (j i) := (front_port z p j i).2.2
  simp only [route,l,l',h,a,g,v]
  have flip (b c d f g : Bool) :
      (b ^^ d ^^ f)=(c ^^ d ^^ g) ↔ c=(b ^^ f ^^ g) :=
    (by decide : ∀ b c d f g : Bool, (b ^^ d ^^ f)=(c ^^ d ^^ g) ↔ c=(b ^^ f ^^ g)) b c d f g
  constructor
  · rintro ⟨s,t,u,v,a,b,c,d,e,f,g,h,i⟩
    have eq (m n : Four) (p₁ : (slot m).1=p.1) (p₂ : (slot n).1=p.1)
        (p₃ : decide (same2 (slot m) p)=decide (same2 (slot n) p)) :
        (slot m).2.1=(slot n).2.1 := by
      simp only [same2,p₁,p₂,true_and,decide_eq_decide] at p₃
      exact (by decide : ∀ x y z : Bool, (x=z ↔ y=z) → x=y) _ _ _ p₃
    rw [←i,←b,eq s t a c d,←eq u v e g h]
    exact (flip ..).mp f
  intro f
  obtain ⟨s,l,m⟩ := pair_slots p.1 x
  obtain ⟨t,a,b⟩ := pair_slots p.1 y
  exact ⟨s,s,t,t,l,m,l,rfl,a,(flip ..).mpr (by rw [m,b,f]),a,rfl,b⟩

end
end KnotRoundTrip.Next.AnyTicket.Flat
