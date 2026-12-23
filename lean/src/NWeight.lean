import NTree

/-! Every binary prefix tree, with arbitrary marked leaves S. The
number of marked leaves offering too few large opposite subtrees
is small in *absolute measure*, even if S itself is very sparse. -/
namespace KnotRoundTrip.Next.Fan
open Finset
open scoped Classical
noncomputable section

variable {n k q l : ℕ}
def weight (s : Finset (Block n)) (k q : ℕ) (v : Block n) : ℕ :=
  2^(k-(rich s v k q).card)
def mass (s : Finset (Block n)) (k q : ℕ) := ∑ v ∈ s, weight s k q v

theorem choices (s : Finset (Block n)) (v : Block n) (k q : ℕ) :
    (rich s v k q).card≤k := by
  simpa using card_le_univ (rich s v k q)

theorem crude (s : Finset (Block n)) (k q : ℕ) : mass s k q≤s.card*2^k := by
  calc
    _ ≤ ∑ _v ∈ s, (2:ℕ)^k := sum_le_sum (fun v _ =>
      Nat.pow_le_pow_right (by decide) (Nat.sub_le k _))
    _ = _ := by simp

theorem child (s : Finset (Block (n+1))) (k : ℕ) (pos : 0<q) (c : Bool) (v : Block n) :
    weight s (k+1) q (put c v) =
      (if c=true ∧ q≤(half s false).card then 1 else 2)*weight (half s c) k q v := by
  rw [weight,weight,split s c v k pos]
  have h := choices (half s c) v k q
  split
  · rw [one_mul];congr 1;omega
  rw [show k+1-(0+(rich (half s c) v k q).card)=k-(rich (half s c) v k q).card+1 by omega,
    pow_succ']

theorem both (s : Finset (Block (n+1))) (k : ℕ) (pos : 0<q) :
    mass s (k+1) q = 2*mass (half s false) k q +
      (if q≤(half s false).card then 1 else 2)*mass (half s true) k q := by
  have a (c : Bool) :
      ∑ v ∈ (half s c).image (put c), weight s (k+1) q v =
        (if c=true ∧ q≤(half s false).card then 1 else 2)*mass (half s c) k q := by
    rw [sum_image (put_single c).injOn,mass,mul_sum]
    exact sum_congr rfl (fun v _ => child s k pos c v)
  unfold mass
  conv_lhs => arg 1; rw [(partition s).1]
  rw [sum_union (partition s).2,a,a]
  simp [mass]

theorem tree (l k : ℕ) (pos : 0<q) (room : 2*q≤2^l)
    (s : Finset (Block (l+k))) : mass s k q ≤ 3^k*2^l := by
  induction k with
  | zero =>
    apply (crude s _ _).trans
    simpa [Block,Fintype.card_fun] using (card_le_univ s)
  | succ k ih =>
    rw [both s k pos,pow_succ',mul_assoc]
    have r := ih (half s true)
    split
    · have u := ih (half s false)
      omega
    · have small : (half s false).card≤q := le_of_not_ge ‹_›
      have a : 2*mass (half s false) k q ≤ 3^k*2^l := by
        apply (Nat.mul_le_mul_left 2 (crude _ k q)).trans
        rw [← mul_assoc,mul_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
          ((Nat.mul_le_mul_left 2 small).trans room)
      omega

def bad (s : Finset (Block n)) (k q r : ℕ) :=
  s.filter (fun v => (rich s v k q).card<r)

theorem few (s : Finset (Block (l+k))) (r : ℕ) (pos : 0<q) (room : 2*q≤2^l) :
    (bad s k q r).card * 2^(k-r) ≤ 3^k*2^l := by
  apply le_trans _ (tree l k pos room s)
  calc
    _ = ∑ _v ∈ bad s k q r, (2:ℕ)^(k-r) := by simp
    _ ≤ ∑ v ∈ bad s k q r, weight s k q v :=
      sum_le_sum fun v h => Nat.pow_le_pow_right (by decide)
        (Nat.sub_le_sub_left (Finset.mem_filter.mp h).2.le k)
    _ ≤ mass s k q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

def width (t : ℕ) := (t+1)+8*t
theorem one (t : ℕ) (s : Finset (Block (width t))) :
    (bad s (8*t) (2^t) (2*t)).card * 2^t ≤ Fintype.card (Block (width t)) := by
  have h := few (l:=t+1) (k:=8*t) (q:=2^t) s (2*t)
    (by exact Nat.two_pow_pos _) (by rw [pow_succ'])
  have h' : 3^(8*t)*2^t≤2^(14*t) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ)^8 * 2 ≤ 2^14) _
  rw [show 8*t-2*t=6*t by omega] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (6*t))
  calc
    _ = (bad s (8*t) (2^t) (2*t)).card * 2^(6*t) * 2^t := by ring
    _ ≤ 3^(8*t)*2^(t+1)*2^t := Nat.mul_le_mul_right _ h
    _ = 3^(8*t)*2^t*2^(t+1) := by ring
    _ ≤ 2^(14*t)*2^(t+1) := Nat.mul_le_mul_right _ h'
    _ ≤ Fintype.card (Block (width t))*2^(6*t) := by
      have size : Fintype.card (Block (width t))=2^width t := by simp [Block,Fintype.card_fun]
      rw [size,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)
end
end KnotRoundTrip.Next.Fan
