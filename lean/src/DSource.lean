import DWeight

/-! For M inputs and their actual transcripts, C equal-transcript
ordered pairs force M^(2M) ≤ C^M (s+1)^(M + total letters). All
arithmetical operations in this file are on natural numbers. -/
namespace KnotRoundTrip.Next.Inside.Coding
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {s : ℕ}

def freq (f : A → List (Fin s)) (w : List (Fin s)) :=
  (univ.filter (fun x => f x=w)).card
def pairs (f : A → List (Fin s)) := ∑ i, freq f (f i)
def charge (f : A → List (Fin s)) := (∑ i, (f i).length)+Fintype.card A
def band (f : A → List (Fin s)) := univ.image f

def bank (A : Type) [Fintype A] := Nat.factorial (Fintype.card A)
def stamp (f : A → List (Fin s)) (w : List (Fin s)) :=
  (bank A / freq f w)*(s+1)^(charge f-(w.length+1))

theorem funded (f : A → List (Fin s)) {w} (v : w∈band f) :
    freq f w*stamp f w=bank A*(s+1)^(charge f-(w.length+1)) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp v
  have p : 0<freq f (f i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have a : freq f (f i) ∣ bank A := Nat.dvd_factorial p (card_le_univ _)
  rw [stamp,←mul_assoc,Nat.mul_div_cancel' a]

theorem room (f : A → List (Fin s)) : ∀ w∈band f, w.length < charge f := by
  intro w v
  obtain ⟨i,z,rfl⟩ := mem_image.mp v
  have pos : 0<Fintype.card A := Fintype.card_pos_iff.mpr ⟨i⟩
  have l := single_le_sum (f:=fun x => (f x).length) (fun _ _ => Nat.zero_le _) z
  unfold charge
  omega

theorem affordable (f : A → List (Fin s)) :
    ∑ i, stamp f (f i) ≤ bank A*(s+1)^charge f := by
  have h : ∀ i∈univ, f i∈band f := fun _ => mem_image_of_mem _
  calc
    _ = ∑ w∈band f, ∑ _∈univ.filter (fun i => f i=w), stamp f w :=
      (sum_fiberwise_of_maps_to' h (stamp f)).symm
    _ = ∑ w∈band f, bank A*(s+1)^(charge f-(w.length+1)) := by
      refine sum_congr rfl fun w m => ?_
      rw [sum_const,nsmul_eq_mul,Nat.cast_id];exact funded f m
    _ ≤ _ := by rw [←mul_sum];exact Nat.mul_le_mul_left _ (kraft s _ _ (room f))

theorem mass (f : A → List (Fin s)) :
    ((∏ i, freq f (f i)) * (∏ i, stamp f (f i))) * (s+1)^charge f =
    (bank A*(s+1)^charge f)^Fintype.card A := by
  have e : charge f=(∑ i, ((f i).length+1)) := by
    simp [charge,sum_add_distrib]
  have z (i : A) : (freq f (f i)*stamp f (f i))*(s+1)^((f i).length+1)=bank A*(s+1)^charge f := by
    have j : f i∈band f := mem_image_of_mem f (mem_univ i)
    rw [funded f j,mul_assoc,←pow_add,Nat.sub_add_cancel (room f _ j)]
  calc
    _ = ∏ i, (freq f (f i)*stamp f (f i))*(s+1)^((f i).length+1) := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,← e]
    _ = _ := by simp only [z,prod_const,card_univ]

theorem rate (f : A → List (Fin s)) {k : ℕ} (size : Fintype.card A=2^k) :
    (Fintype.card A ^ 2)^Fintype.card A ≤ (pairs f)^Fintype.card A*(s+1)^charge f := by
  let M := Fintype.card A
  let C := bank A*(s+1)^charge f
  let a := ∏ i, freq f (f i)
  let b := ∏ i, stamp f (f i)
  have l : M^M*a ≤ (pairs f)^M := by
    simpa only [card_univ,pairs] using am univ (fun i => freq f (f i)) k (by rwa [card_univ])
  have r : M^M*b ≤ C^M := by
    apply le_trans _ (Nat.pow_le_pow_left (affordable f) M)
    simpa only [card_univ] using am univ (fun i => stamp f (f i)) k (by rwa [card_univ])
  have v : 0<C := Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.succ_pos _))
  apply Nat.le_of_mul_le_mul_right _ (show 0<C^M from Nat.pow_pos v)
  change (M^2)^M*C^M≤(pairs f)^M*(s+1)^charge f*C^M
  calc
    _ = (M^M*a)*(M^M*b)*(s+1)^charge f := by
      have z : a*b*(s+1)^charge f=C^M := mass f
      rw [←z,pow_right_comm M 2 M]
      ring
    _ ≤ ((pairs f)^M*C^M)*(s+1)^charge f := Nat.mul_le_mul_right _ (Nat.mul_le_mul l r)
    _ = _ := by ring

end
end KnotRoundTrip.Next.Inside.Coding
