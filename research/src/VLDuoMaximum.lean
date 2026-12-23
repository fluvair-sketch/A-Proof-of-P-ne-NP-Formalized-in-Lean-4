import VLDuoSparse

/-!
A fixed history has a full interval of exposed prices. Its upper
end is the exponent of the order of 2c modulo Q. In particular the
same input (1,Q-1) always reaches the upper end of this family.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
variable {q c t h j : ℕ}

def Dies (q c j : ℕ) := (2:ℕ)^q ∣ 2^j*(2*c)
theorem some_death (q c : ℕ) : ∃ j, Dies q c j := ⟨q,dvd_mul_right _ _⟩
def top (q c : ℕ) := Nat.find (some_death q c)
theorem dies (q c : ℕ) : Dies q c (top q c) := Nat.find_spec _

theorem top_zero : top q c=0 ↔ 2^q∣2*c := by
  constructor
  · intro e
    have h := dies q c
    rwa [e,Dies,pow_zero,one_mul] at h
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (some_death q c) (by rwa [Dies,pow_zero,one_mul]))

theorem top_lt (p : 0<q) (c : ℕ) : top q c<q := by
  have e : Dies q c (q-1) := by
    rw [Dies,← mul_assoc,← pow_succ,Nat.sub_add_cancel p]
    exact dvd_mul_right _ _
  exact lt_of_le_of_lt (Nat.find_min' (some_death _ _) e) (by omega)

theorem depth_le (q t c : ℕ) : depth q t (c*t)≤top q c := by
  by_cases b : 2∣t
  · obtain ⟨n,rfl⟩ := b
    apply Nat.find_min' (exists_stop q (2*n) (c*(2*n)))
    right
    rw [← mul_assoc c,mul_comm c 2,← mul_assoc]
    exact dvd_mul_of_dvd_left (dies q c) _
  · have odd : Odd (t+2) := ⟨(t+2)/2,by omega⟩
    have l : depth q t (c*t)≤0 := Nat.find_min' _
      (Or.inl ⟨t+2,odd,by simp⟩)
    exact l.trans (Nat.zero_le _)

theorem above_two (div : 4∣t+2) :
    2^q ∣ 2^j*(c*t) ↔ Dies q c j := by
  have ev : 2∣t := by omega
  obtain ⟨v,rfl⟩ := ev
  have odd : Odd v := ⟨v/2,by omega⟩
  have co : Nat.Coprime (2^q) v := ((Nat.coprime_two_right.mpr odd).pow_right _).symm
  rw [← mul_assoc c,mul_comm c 2,← mul_assoc]
  exact ⟨co.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem bound_sum (a : 2^j∣t+2) (b : ∀ k<j, ¬2^q∣2^k*(c*t)) :
    j≤depth q t (c*t) := by
  by_contra! small
  rcases stop q t (c*t) with ⟨u,odd,y⟩|yes
  · have z := (pow_dvd_pow 2 (show depth q t (c*t)+1≤j from small)).trans a
    rw [y,pow_succ,mul_dvd_mul_iff_left
      (by positivity : (2:ℕ)^depth q t (c*t)≠0)] at z
    obtain ⟨w,e⟩ := odd
    omega
  · exact b _ small yes

theorem large_sum (div : 4∣t+2) (e : 2^h∣t+2) (z : h≤top q c) :
    h≤depth q t (c*t) := by
  apply bound_sum e
  intro k b v
  have s := (above_two div).mp v
  exact not_lt_of_ge (Nat.find_min' (some_death q c) s) (b.trans_le z)

theorem maximum (p : 2≤q) (c : ℕ) :
    depth q (2^q-2) (c*(2^q-2))=top q c := by
  have k : 4∣(2:ℕ)^q := pow_dvd_pow 2 p
  have z : (2:ℕ)^q-2+2=2^q := Nat.sub_add_cancel
    ((show 2≤4 by decide).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) p))
  exact le_antisymm (depth_le _ _ _) (large_sum (by rw [z];exact k)
    (by rw [z];exact pow_dvd_pow _ (top_lt (by omega) c).le) le_rfl)

theorem every (p : 2≤q) (b : h≤top q c) :
    ∃ t, depth q t (c*t)=h := by
  by_cases high : h=top q c
  · exact ⟨_,(maximum p c).trans high.symm⟩
  have u : h<top q c := lt_of_le_of_ne b high
  rcases (show h=0 ∨ h=1 ∨ 2≤h by omega) with z|z|z
  · subst h
    exact ⟨0,Nat.eq_zero_of_le_zero (Nat.find_min' _ (Or.inr (by simp)))⟩
  · subst h
    refine ⟨4,?_⟩
    rw [at_five,ite_eq_right]
    intro eq
    have t : Dies q c 1 := by rw [Dies,show 2^1*(2*c)=c*4 by ring];exact eq
    exact not_lt_of_ge (Nat.find_min' (some_death q c) t) u
  · have z0 : 4∣(2:ℕ)^h := pow_dvd_pow 2 z
    have size : (2:ℕ)^h-2+2=2^h := Nat.sub_add_cancel
      ((show 2≤4 by decide).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) z))
    refine ⟨2^h-2,le_antisymm ?_ (large_sum (by rw [size];exact z0) (by rw [size]) b)⟩
    exact Nat.find_min' _ (Or.inl ⟨1,⟨0,rfl⟩,by rw [size,mul_one]⟩)

end
end VerifierLift.Duo
