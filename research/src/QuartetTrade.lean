import QuartetSettle
import QuartetSharp
import QuartetDefect

/-! The budget is sharp at both extremes. A zero-Y optimum exchanges precisely two copies on each row. Four copies of one actual witness have no exchange. The two kinds of optimum need not coincide. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {p : Key} {e : Bool}
def toll (e a : Bool) (p : Key) := if p.1=a ∧ twist e p=true then (1:ℕ) else 0

theorem exact_shift (g : j<Tandem.span z) (h : optimal z F j)
    (k : parity F e) (r : Routes F j) (i : Four) (p : Key) :
    Traffic.crossing p (key (F hub i)) (key (F hub (r.atEnd p i))) =
    toll e (F hub i 0) p := by
  by_cases a : F hub i 0=p.1
  · have l := r.witness p i a
    have w : passage F j p (F hub i 1) (F hub (r.atEnd p i) 1) := ⟨_,l,rfl⟩
    have y := (transport g h.1 (optimal_iff.mp h).2 k p _ _).mp w
    have b := (r.projection p i).1
    have u : F hub i 2≠F hub (r.atEnd p i) 2 ↔ twist e p=true := by
      rw [k i,k (r.atEnd p i),b,y]
      exact (by decide : ∀ x y z t : Bool, (x ^^ y ^^ z)≠(x ^^ (y ^^ t) ^^ z) ↔ t=true) _ _ _ _
    simp only [Traffic.crossing,toll,key,u,a,true_and]
  simp [Traffic.crossing,key,toll,a,Ne.symm a]

theorem per_record (e a : Bool) : (∑ p : Key, toll e a p)=2 := by
  simp only [Key,Fintype.sum_prod_type,Fintype.sum_bool]
  cases e <;> cases a <;> decide

theorem all_moves (g : j<Tandem.span z) (h : optimal z F j) (r : Routes F j) : r.V=8 := by
  obtain ⟨e,k,_⟩ := centre_forced g h
  rw [Routes.V,Finset.sum_comm]
  simp_rw [exact_shift g h k,per_record]
  simp [Four]

def identical (a : TotalAssignment) (j : ℕ) : Routes (constant a) j where
  enter _ := Equiv.refl _
  hand _ := Equiv.refl _
  exit _ := Equiv.refl _
  branch _ := Equiv.refl _
  fromCore _ _ := ⟨rfl,rfl⟩
  overH _ _ := ⟨rfl,rfl⟩
  toCore _ _ := ⟨rfl,rfl⟩
  overY _ _ := ⟨rfl,rfl⟩

theorem stationary (a : TotalAssignment) (j : ℕ) : (identical a j).V=0 := by
  simp [Routes.V,Traffic.crossing,constant]

def exactSync (z : W) (j : ℕ) :=
  ∃ F, honest z F ∧ cost F j=4 ∧ ∃ r : Routes F j, r.V=0
theorem sync_iff (g : j<Tandem.span z) : exactSync z j ↔ Tandem.test z := by
  refine ⟨fun ⟨_,v,_⟩ => (honest_iff z).mp ⟨_,v⟩,fun h => ?_⟩
  obtain ⟨a,t,m⟩ := cheap_assignment h
  refine ⟨_,⟨const_local t,_,const_glue a z⟩,?_,_,stationary a j⟩
  rw [paid g (const_glue a z)]
  simp [m]

theorem tradeoff (g : j<Tandem.span z) :
    (∀ F, Local z F → Nonempty (Routes F j) ∧ ∀ r : Routes F j, 8≤2*cost F j+r.V) ∧
    (∀ e, optimal z (records e) j) ∧
    (∀ F, optimal z F j → cost F j=0 ∧ ∀ r : Routes F j, r.V=8) ∧
    (exactSync z j ↔ Tandem.test z) :=
  ⟨fun _ h => ⟨routing g h,fun r => r.debit g h⟩,fun e => (incompatibility g).1 e |>.1,
    fun _ h => ⟨(cost_zero ..).mpr (optimal_iff.mp h).2,all_moves g h⟩,sync_iff g⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet
