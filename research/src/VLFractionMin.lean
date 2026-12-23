import VLFractionShift

/-!
All attainable thresholds between consecutive q-bit levels on a
paired frame. The Bool argument fixes just the SUM of the small
errors to zero. The two individual small errors are unrestricted.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay Residue
variable {E q b s : ℕ}

def fee (locked : Bool) (q b s : ℕ) :=
  if s=0 then 0 else if b=1 then q else
    if locked=true ∨ b=2 then min q (2*s) else s

def price (locked : Bool) (E r q b s : ℕ) :=
  q*(2^E-b+r)+fee locked q b s

def feasible (locked : Bool) (t : Run E) (q b s : ℕ) (u : Book E) :=
  u.run=t ∧ Accurate u q ∧ keeps u q b s ∧ (locked=true → u.first.L+u.second.L=0)

def costs (locked : Bool) (t : Run E) (q b s : ℕ) :=
  {p | ∃ u : Book E, feasible locked t q b s u ∧ u.total q=p}

namespace Frame
variable {R : Type} [Fintype R] [DecidableEq R] (F : Frame E R) {t : Run E}
  {locked : Bool} {u : Book E}

theorem lower (same : DefectBill.change t=F.total) (hq : E+1≤q)
    (room : b≤Fintype.card R) (start : b=0 → s=0) (h : feasible locked t q b s u) :
    price locked E (Fintype.card R) q b s ≤ u.total q := by
  obtain ⟨r,a,g,fixed⟩ := h
  have e : DefectBill.change u.run=F.total := by rw [r,same]
  have c : Clear 0 (DefectBill.change u.run) := by rw [e];exact F.integral _
  have square : DefectBill.change u.run*DefectBill.change u.run=0 := by rw [e];exact F.nil
  have test : Dual (DefectBill.change u.run) R := by rw [e];exact F.dual
  have base := exponents ((lost g (Fintype.card R)).trans (actual _ square c test hq a))
  unfold price fee
  split
  · next z => rwa [z] at base
  · next nonzero =>
    have p := Nat.pos_of_ne_zero nonzero
    have cap := F.room
    split
    · next z =>
      subst b
      have high : q*(2^E+Fintype.card R)≤u.total q := by
        by_contra! l
        have lt := first_drop _ c square test l
        have bnd := exponents (Nat.le_trans g lt)
        omega
      rw [← Nat.mul_succ,show (2^E-1+Fintype.card R).succ=2^E+Fintype.card R by omega]
      exact high
    split
    · next h =>
      rcases h with eq|eq
      · exact no_small c square test a (fixed eq) g
      · subst b
        exact second c square test (by omega) p a g
    · exact base

theorem whole_steps (same : DefectBill.change t=F.total) (q : ℕ)
    (large : b≤Fintype.card R) :
    ∃ u, feasible locked t q b 0 u ∧ u.total q≤q*(2^E-b+Fintype.card R) := by
  obtain ⟨S,_,e⟩ := Finset.exists_subset_card_eq (s:=Finset.univ (α:=R)) (n:=b)
    (by rwa [Finset.card_univ])
  obtain ⟨u,a,c,h⟩ := F.kept_whole t same S
  obtain ⟨ok,kept,lo⟩ := h q
  rw [e] at kept lo
  refine ⟨u,⟨a,ok,kept,fun _ => c⟩,?_⟩
  have r := F.room
  rwa [show 2^E-b+Fintype.card R=2^E+(Fintype.card R-b) by omega]

theorem round_up (same : DefectBill.change t=F.total)
    (p : 0<b) (large : b≤Fintype.card R) (le : s≤q) :
    ∃ u, feasible locked t q b s u ∧ u.total q≤q*(2^E-b+Fintype.card R)+q := by
  obtain ⟨u,⟨a,c,h,z⟩,paid⟩ := F.whole_steps (locked:=locked) (b:=b-1) same q (by omega)
  have cap := F.room
  have e : 2^E-(b-1)=2^E-b+1 := by omega
  refine ⟨u,⟨a,c,?_,z⟩,?_⟩
  · unfold keeps at h ⊢
    rw [e,Nat.mul_succ] at h
    exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add le_rfl le)).trans h
  · rwa [show 2^E-(b-1)+Fintype.card R=2^E-b+Fintype.card R+1 by omega,Nat.mul_succ] at paid

theorem two_shift (same : DefectBill.change t=F.total)
    (p : 2≤b) (large : b≤Fintype.card R) (le : s≤q) :
    ∃ u, feasible locked t q b s u ∧ u.total q≤q*(2^E-b+Fintype.card R)+2*s := by
  obtain ⟨T,_,e⟩ := Finset.exists_subset_card_eq (s:=Finset.univ (α:=R)) (n:=b)
    (by rwa [Finset.card_univ])
  obtain ⟨i,j,hi,hj,ne⟩ := Finset.one_lt_card_iff.mp (show 1<T.card by omega)
  obtain ⟨u,a,g,z,c,paid⟩ := F.achieved _ same hi hj (Ne.symm ne) le
  rw [e] at c paid
  exact ⟨u,⟨a,g,c,fun _ => z⟩,paid⟩

theorem three_shift (same : DefectBill.change t=F.total) (limit : F.bounded)
    (p : 3≤b) (large : b≤Fintype.card R) (le : s≤q) :
    ∃ u, feasible false t q b s u ∧ u.total q≤q*(2^E-b+Fintype.card R)+s := by
  obtain ⟨T,_,e⟩ := Finset.exists_subset_card_eq (s:=Finset.univ (α:=R)) (n:=b)
    (by rwa [Finset.card_univ])
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp (show 2<T.card by omega)
  obtain ⟨u,a,g,c,_,_,paid⟩ := F.best limit _ same hi hj hk (Ne.symm ij)
    (Ne.symm ik) (Ne.symm jk) le
  rw [e] at c paid
  exact ⟨u,⟨a,g,c,by simp⟩,paid⟩

theorem minimum (same : DefectBill.change t=F.total) (hq : E+1≤q)
    (large : b≤Fintype.card R) (le : s≤q) (start : b=0 → s=0)
    (small : locked=false → 3≤b → F.bounded) :
    IsLeast (costs locked t q b s) (price locked E (Fintype.card R) q b s) := by
  have lb := fun u => F.lower (locked:=locked) (u:=u) same hq large start
  refine ⟨?_,?_⟩
  · suffices ∃ u, feasible locked t q b s u ∧ u.total q≤price locked E (Fintype.card R) q b s by
      obtain ⟨u,h,a⟩ := this
      exact ⟨u,h,le_antisymm a (lb u h)⟩
    unfold price fee
    split
    · next z => subst s;exact F.whole_steps same q large
    · next nz =>
      have pos : 0<b := by omega
      split
      · exact F.round_up same pos large le
      · next ne =>
        split
        · rcases le_total q (2*s) with l|l
          · rw [min_eq_left l];exact F.round_up same pos large le
          · rw [min_eq_right l];exact F.two_shift same (by omega) large le
        · next h =>
          have b3 : 3≤b := by omega
          have no : locked=false := Bool.eq_false_iff.mpr (fun e => h (Or.inl e))
          subst locked
          exact F.three_shift same (small rfl b3) b3 large le
  · rintro _ ⟨u,h,rfl⟩;exact lb u h

end Frame
end
end VerifierLift.Fraction
