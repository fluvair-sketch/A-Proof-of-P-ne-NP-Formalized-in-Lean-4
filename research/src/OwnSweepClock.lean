import OwnMenuMain
import OwnSweepWordData

/-! Three externally chosen clocks refer to the same source run.
The last rewind has one point at each head position u in [0,H].
All of these queries fit in the single input label. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (T : ℕ → ℕ)

def zeroAt (n : ℕ) := Menu.moment A T n-(3*j+2)
def span (j t : ℕ) := 3*(j+1)*(t-1)
def bill (q n : ℕ) := 2*(zeroAt A T n).size+2*(span j (T n)).size+2*q.size+6

theorem short (j n b t : ℕ) (p : 0<t) :
    span j t+(3*j+2)≤RealAuthor.stamp j n b t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [Nat.succ_eq_add_one,RealAuthor.formula,span,Nat.add_sub_cancel]
  rw [show 6*(j+1)*u=2*(3*(j+1)*u) by ring]
  omega

theorem bounds (n : ℕ) (pos : 0<T n) :
    span j (T n)≤zeroAt A T n ∧ zeroAt A T n≤Menu.moment A T n ∧
    Menu.moment A T n≤Contest.elapsed A T n := by
  let b := n-(2*(Cylinder.desc A).length+2)
  have e := Menu.gap j n b (T n) pos
  have u := short j n b (T n) pos
  refine ⟨?_,Nat.sub_le ..,Nat.sub_le ..⟩
  change span j (T n)≤Finish.duration j n b (T n) - (10+6*(j+1)*T n) - (3*j+2)
  omega

theorem cost (modest : Growth.modest T) :
    ∃ H, ∀ n≥H, (Contest.elapsed A T n).size≤3*(n/128) := by
  obtain ⟨a,h⟩ := modest
  obtain ⟨b,g⟩ := Growth.beats 128 (by decide) (9*j+28) 1
  refine ⟨max a b,fun n l => ?_⟩
  obtain ⟨u,v⟩ := max_le_iff.mp l
  have enough := g n v
  rw [pow_one] at enough
  have size : (2*n+9*j+27).size≤n/128 :=
    Nat.size_le.mpr ((show 2*n+9*j+27 < (9*j+28)*(n+1) by nlinarith).trans_le enough)
  exact (Growth.stamp_bound j n _ _ (Nat.sub_le ..) (h n u)).trans (by omega)

def suffixBits (q n : ℕ) (y : Bits) := label (zeroAt A T n) (span j (T n)) q y
def inputAt (mask : Bits) (q n : ℕ) (y : Bits) := Menu.inputAt A T mask n (suffixBits A T q n y)
def spare (mask : Bits) (q n : ℕ) := Menu.spare A T mask n-bill A T q n

theorem size (q n : ℕ) (y : Bits) : (suffixBits A T q n y).length=bill A T q n+y.length := by
  simp only [suffixBits,label,pair_length,Tag.pack,Nat.length_toBits,bill]
  omega

theorem inj (mask : Bits) (q n : ℕ) : Function.Injective (inputAt A T mask q n) := by
  intro x y h
  have e := Menu.injective A T mask n h
  simpa only [suffixBits,label,pair,List.append_cancel_left_eq] using e

theorem reserve (g : Growth.modest T) (mask : Bits) (q : ℕ) :
    ∃ N, ∀ n≥N, 0<T n →
      3*n/4≤spare A T mask q n ∧ bill A T q n≤Menu.spare A T mask n := by
  obtain ⟨m,h⟩ := cost A T g
  let K := Cylinder.overhead A+Tag.cost A 0+2*mask.length+2*q.size+10
  refine ⟨max m (64*K),fun n l pos => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  have small := h n a
  obtain ⟨u,v,w⟩ := bounds A T n pos
  have time := Nat.size_le_size w
  have zero := Nat.size_le_size v
  have width := Nat.size_le_size u
  have price := Contest.cost A (Contest.elapsed A T n)
  unfold K at b
  unfold spare Menu.spare Contest.spare Menu.extraCost bill
  omega

theorem free (g : Growth.modest T) (H : ℕ) (mask : Bits) (q : ℕ) :
    ∃ N, ∀ n≥N, 0<T n → 3*n/4≤spare A T mask q n ∧
      (Menu.moment A T n).size≤n ∧ Tag.cost A (Contest.elapsed A T n)≤n ∧
      ∀ y : Bits, y.length=spare A T mask q n →
        (inputAt A T mask q n y).length=n ∧
        ∃ d≥H, Shore.page A d=inputAt A T mask q n y ∧
          Contest.Printed A d (T (Shore.page A d).length) := by
  obtain ⟨N,get⟩ := Menu.free A T g H mask
  obtain ⟨M,pay⟩ := reserve A T g mask q
  refine ⟨max N M,fun n l pos => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨_,s,t,u⟩ := get n a
  obtain ⟨high,room⟩ := pay n b pos
  refine ⟨high,s,t,fun y len => u (suffixBits A T q n y) ?_⟩
  rw [size,len,spare,Nat.add_sub_of_le room]

theorem word {q d n : ℕ} {mask y : Bits} (e : Shore.page A d=inputAt A T mask q n y) :
    Shore.page A d=pair (Cylinder.desc A)
      (Menu.payload A (Contest.elapsed A T n) (Menu.moment A T n) mask
        (label (zeroAt A T n) (span j (T n)) q (y++[true]))) := by
  have w := Menu.word A T (y:=suffixBits A T q n y) e
  have app : suffixBits A T q n y ++ [true]=label (zeroAt A T n) (span j (T n)) q (y++[true]) := by
    simp only [suffixBits,label,pair,List.append_assoc]
  rw [app] at w
  exact w

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.bounds
#print axioms CoastlineQ.Own.Sweep.free
#print axioms CoastlineQ.Own.Sweep.inj
