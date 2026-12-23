import VLStateCount

/-!
A fixed exponent two works without any assumption. The growing
exponent characterization still requires new information. Also
records how the finite normalized screens imply the full scalar
claims; the external finite computation is an explicit hypothesis.
-/
namespace VerifierLift.Relabel
noncomputable section
open scoped Classical
open PNP.TriangleSimulation
open Single (Raw pass good pin read number)
open Inventory (domain member)
open LivePairs (Query yes)
variable {m d L : ℕ}

def Opposite (p : Raw m) (d L : ℕ) :=
  ∃ a∈domain L, ∃ b∈domain L, yes a ∧ ¬yes b ∧ response d p a=response d p b

def Screen (h : 2≤m) (d L : ℕ) :=
  ∀ p : Raw m, p.2 0=fromZero h → p.2 1=fromOne h → Opposite p d L

theorem reduction (m2 : 2≤m) (big : 14≤L) (s : Screen m2 d L) (p : Raw m) :
    Opposite p d L := by
  by_cases e : p.2 0=p.2 1
  · exact ⟨_,points true big,_,points false big,(names _).mpr rfl,
      mt (names _).mp (by decide),constant e _⟩
  · let t : Labels m := ⟨(p.2 0,p.2 1),e⟩
    let f := (perm m2 t).symm
    have x : (change f p).2 0=fromZero m2 :=
      (Equiv.symm_apply_eq (perm m2 t)).mpr (sends m2 t).1.symm
    have y : (change f p).2 1=fromOne m2 :=
      (Equiv.symm_apply_eq (perm m2 t)).mpr (sends m2 t).2.symm
    obtain ⟨a,u,b,v,g,z,h⟩ := s _ x y
    rw [equivariant,equivariant] at h
    exact ⟨a,u,b,v,g,z,f.injective h⟩

theorem passed (m2 : 2≤m) (big : 14≤L) (s : Screen m2 d L) :
    Single.loses m d L := by
  rw [← Single.empty,Single.pass,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro p ok
  obtain ⟨a,i,b,j,z,h,e⟩ := reduction m2 big s p
  have eq : Single.read (Single.pin d p) a=Single.read (Single.pin d p) b := congrArg Fin.val e
  rw [Single.entry.mp ok _ i,Single.entry.mp ok _ j,Single.bit,Single.bit,
    ite_eq_left z,ite_eq_right h] at eq
  contradiction

def partial_limit (m : ℕ) := m^(m^2+3)

theorem available (h : 2≤m) (d : ℕ) (big : 14≤L) :
    pass m d L < partial_limit m ∧
    Single.near 2 m d L ∧
    Single.expensive 2 m d L (Single.bits m) ∧
    VerifierLift.Raw.base m L∉VerifierLift.Raw.allowed m d L (partial_limit m-1) := by
  have lt := two_powers h big d
  have eq : partial_limit m*m^2=number m := by rw [partial_limit,← pow_add];rfl
  have less : pass m d L<partial_limit m :=
    lt_of_not_ge fun lo => not_lt_of_ge (eq.ge.trans (Nat.mul_le_mul_right _ lo)) lt
  have pos : 0<partial_limit m := by unfold partial_limit;positivity
  have a : 4≤m^2 := Nat.pow_le_pow_left h 2
  have space : partial_limit m-1+3≤number m := by
    have z := Nat.mul_le_mul_left (partial_limit m) a
    omega
  have rare : ¬Single.regular 2 m d L :=
    not_le.mpr (show pass m d L*m^2<Fintype.card (Raw m) by rw [Single.tables];exact lt)
  refine ⟨less,Single.close_rank.mpr rare,(Single.close_price
    (by unfold Single.bits;omega) (Single.enough m)).mpr rare,?_⟩
  rw [VerifierLift.Raw.available space]
  omega

theorem ternary (s : Screen (m:=3) (by decide) d L) (big : 14≤L) :
    pass 3 d L=0 ∧ Single.High 3 d L ∧
    IsLeast {r | Width (Single.populationTensor 3 d L) r} 14348924 ∧
    IsLeast {p | Pay (Single.populationTensor 3 d L) 128 p} 1836662272 ∧
    VerifierLift.Raw.rise 3 d L := by
  have y := passed (by decide : 2≤3) big s
  have a := (Single.empty _ _ _).mpr y
  obtain ⟨r,p⟩ := Single.ternary y
  exact ⟨a,(Single.bands _ _ _).1.mpr y,r,p,(VerifierLift.Raw.jump (by decide : 2≤3) d L).1.mpr a⟩

end
end VerifierLift.Relabel
