import TicketWidth

/-! The low block of the quotient by a power of two determines the
entire number of satisfying assignments at the common width floor(n/2).
No change to the CNF, address convention, or gate is needed. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

def unit (x : W) := 2^(extra x+2)
def base (x : W) := 2^(extra x+1)
def early (x : W) := ∑ m∈range (core x), count x m*weight (x.length+1) m

theorem short (x : W) : unit x*base x ∣ early x := by
  apply dvd_sum
  intro m h
  have l := mem_range.mp h
  have e := (bounds x).1
  apply dvd_mul_of_dvd_right
  rw [unit,base,←pow_add,weight,show 4=(2:ℕ)^2 by rfl,←pow_mul]
  exact pow_dvd_pow _ (by omega)

theorem geometric (n : ℕ) : (∑ i∈range n, 2^i)+1=2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ];omega

theorem block_sum (x : W) :
    (∑ i∈range (extra x+1), count x (core x+i)*weight (x.length+1) (core x+i)) =
    unit x*(assignments x*(base x-1)) := by
  let d := extra x
  have l := (bounds x).1
  have geom : (∑ i∈range (d+1), 2^(d-i))=base x-1 := by
    have q := sum_range_reflect (fun i : ℕ => (2:ℕ)^i) (d+1)
    simp only [Nat.add_sub_cancel] at q
    change _=2^(d+1)-1
    rw [q]
    have := geometric (d+1);omega
  rw [←geom,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i h
  have m := Nat.le_of_lt_succ (mem_range.mp h)
  rw [split_width x i m,assignments,unit,weight,show 4=(2:ℕ)^2 by rfl,←pow_mul,mul_assoc,
    ←pow_add,mul_left_comm,←pow_add]
  congr 2
  change _=extra x+2+(extra x-i)
  omega

theorem packed (x : W) :
    rank x=early x+unit x*(assignments x*(base x-1)) := by
  rw [series,show x.length+2=core x+(extra x+1) by have := (bounds x).1;omega,
    sum_range_add,block_sum];rfl

theorem factor (x : W) : unit x∣rank x ∧
    base x ∣ (rank x/unit x+assignments x) := by
  obtain ⟨r,t⟩ := short x
  have e : rank x = unit x*(base x*r+assignments x*(base x-1)) := by
    rw [packed,t];ring
  rw [e]
  have p : 0<unit x := by unfold unit;positivity
  have j : 0<base x := by unfold base;positivity
  rw [Nat.mul_div_cancel_left _ p]
  refine ⟨dvd_mul_right _ _,⟨r+assignments x,?_⟩⟩
  rw [Nat.mul_sub_left_distrib,mul_one]
  have a := Nat.mul_le_mul_left (assignments x) (show 1≤base x from j)
  rw [mul_one] at a
  rw [add_assoc,Nat.sub_add_cancel a];ring

end
end KnotRoundTrip.Next.Tickets
