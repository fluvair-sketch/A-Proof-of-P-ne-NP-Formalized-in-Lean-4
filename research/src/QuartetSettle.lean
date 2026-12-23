import QuartetMatching
import QuartetCharge
import QuartetWalk
import QuartetGluing

/-! The same numerical inequality for the four-record board, for every independently matched set of overlap permutations. There is no choice of a favourable permutation in the bound. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {p : Key}

namespace Routes
variable (r : Routes F j)
def atRight (p : Key) := (r.enter p).trans (r.hand p)
def atEnd (p : Key) := (r.atRight p).trans (r.exit p)
def atLast (p : Key) := (r.atRight p).trans (r.branch p)
theorem projection (p : Key) (i : Four) :
    F hub (r.atEnd p i) 0 = F hub i 0 ∧
    F hub (r.atEnd p i) 2 = F (last j p) (r.atLast p i) 2 := by
  have a := r.fromCore p i
  have b := r.overH p (r.enter p i)
  have c := r.toCore p (r.atRight p i)
  have d := r.overY p (r.atRight p i)
  exact ⟨c.1.trans (b.1.trans a.1),c.2.trans d.1.symm⟩

theorem step (r : Routes F j) (g : j<Tandem.span z) (h : Local z F)
    (p : Key) (i : Four) (k : key (F hub i)=p) (e : F hub (r.atEnd p i) 2=p.2.2) :
    F (last j p) (r.atLast p i) (gateY j p)=true := by
  have a := r.fromCore p i
  have b := r.overH p (r.enter p i)
  have d := r.overY p (r.atRight p i)
  have u : F hub i 0=p.1 := congrArg Prod.fst k
  have v : F hub i 1=p.2.1 := congrArg (fun x : Key => x.2.1) k
  have q := first_guard g h p _ (a.1.trans u) (a.2.trans v)
  exact second_guard g h p _ (d.2.trans (b.2.trans q))
    ((r.projection p i).2.symm.trans e)

def traffic (r : Routes F j) (g : j<Tandem.span z) (h : Local z F) : Traffic Four where
  base i := key (F hub i)
  turn := r.atEnd
  paid p i := F (last j p) (r.atLast p i) (gateY j p)
  preserved p i := (r.projection p i).1
  service p i := r.step g h p i
def V (r : Routes F j) := ∑ p, ∑ i, Traffic.crossing p (key (F hub i)) (key (F hub (r.atEnd p i)))

theorem rate (r : Routes F j) (g : j<Tandem.span z) (h : Local z F) :
    (r.traffic g h).gates=cost F j := by
  apply Finset.sum_congr rfl
  intro p _
  rw [ticks_sum]
  exact Equiv.sum_comp (r.atLast p) (fun i => (F (last j p) i (gateY j p)).toNat)

theorem debit (r : Routes F j) (g : j<Tandem.span z) (h : Local z F) :
    8≤2*cost F j+r.V := by
  have v := (r.traffic g h).price
  rw [r.rate g h] at v
  exact v
theorem exact_debit (r : Routes F j) (g : j<Tandem.span z) (h : Local z F) :
    2*cost F j+r.V=8+∑ p, ∑ i, (r.traffic g h).extra p i := by
  have v := (r.traffic g h).identity
  rw [r.rate g h] at v
  exact v
theorem witness (r : Routes F j) (p : Key) (i : Four) (u : F hub i 0=p.1) :
    Walk F j p (F hub i 1) (i,r.enter p i,r.atRight p i,r.atEnd p i) := by
  have a := r.fromCore p i
  have b := r.overH p (r.enter p i)
  have c := r.toCore p (r.atRight p i)
  exact ⟨u,rfl,a.1.trans u,a.2,b.1.trans (a.1.trans u),b.2.symm,
    (r.projection p i).1.trans u,c.2⟩
end Routes

end
end KnotRoundTrip.Next.AnyTicket.Quartet
