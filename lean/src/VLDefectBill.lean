import ActualBook
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
An exact classification under zero error. If D = Zhat - F is integral,
the optimal sum is q(N + rank (D(1-D))). The overlap is precisely the
obstruction to D being a projection, including oblique projections.
-/
namespace VerifierLift.DefectBill
noncomputable section
open PNP Replay Determinant
variable {E : ℕ}

section Rank
variable {I : Type} [Fintype I] [DecidableEq I]

theorem overlap (D : Matrix I I ℝ) :
    (1-D).rank + D.rank = Fintype.card I + (D*(1-D)).rank := by
  let U := (1-D).mulVecLin
  let V := D.mulVecLin
  have pair (x : I → ℝ) : U x + V x = x := by
    change ((1-D).mulVecLin + D.mulVecLin) x = _
    rw [← Matrix.mulVecLin_add, sub_add_cancel, Matrix.mulVecLin_one]
    rfl
  have symm (x : I → ℝ) : V (U x) = U (V x) := by
    change (D.mulVecLin.comp (1-D).mulVecLin) x =
      ((1-D).mulVecLin.comp D.mulVecLin) x
    rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,Matrix.one_mul]
  have sup : LinearMap.range U ⊔ LinearMap.range V = ⊤ := by
    refine eq_top_iff.mpr (fun x _ => ?_)
    exact Submodule.mem_sup.mpr ⟨U x,⟨x,rfl⟩,V x,⟨x,rfl⟩,pair x⟩
  have inf : LinearMap.range U ⊓ LinearMap.range V = LinearMap.range (V.comp U) := by
    apply le_antisymm
    · rintro x ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨a+b,?_⟩
      rw [LinearMap.comp_apply,map_add,map_add,ha,symm b,hb,add_comm,pair]
    · rintro x ⟨a,rfl⟩
      exact ⟨⟨V a,(symm a).symm⟩,⟨U a,rfl⟩⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range U) (LinearMap.range V)
  rw [sup,inf,finrank_top,Module.finrank_pi] at h
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul]
  exact h.symm

theorem zero_rank (D : Matrix I I ℝ) : D.rank = 0 ↔ D=0 := by
  constructor
  · intro h
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    apply Matrix.toLin'.injective
    change D.mulVecLin = (0 : Matrix I I ℝ).mulVecLin
    rwa [Matrix.mulVecLin_zero]
  · rintro rfl
    exact Matrix.rank_zero

theorem projection (D : Matrix I I ℝ) :
    (1-D).rank + D.rank = Fintype.card I ↔ D*D=D := by
  rw [overlap, Nat.add_eq_left, zero_rank, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm]

end Rank

def Exact (u : Book E) := u.first.G=0 ∧ u.second.G=0 ∧ u.first.L=0 ∧ u.second.L=0

theorem individual {A : Square E} (b : Bill (E:=E) A) (q : ℕ) (g : b.G=0) (l : b.L=0) :
    q*A.rank ≤ b.price q := by
  have eq := b.identity
  rw [g,l,add_zero,add_zero] at eq
  calc
    q*A.rank = q*(∑ i, (b.parts i).matrix).rank := by rw [← eq]
    _ ≤ q*∑ i, (b.parts i).matrix.rank :=
      Nat.mul_le_mul_left _ (rank_sum_le _ Finset.univ)
    _ ≤ b.price q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_add_right _ _) (b.parts i).rank_cap

def change (r : Run E) := r.Zhat - r.F

theorem first_eq (r : Run E) : r.Z-r.Zhat = 1-change r :=
  eq_sub_of_add_eq (diagonal r)

def excess (r : Run E) := (change r * (1-change r)).rank

theorem floor (u : Book E) (q : ℕ) (ok : Exact u) :
    q*(2^E+excess u.run) ≤ u.total q := by
  obtain ⟨g,h,l,m⟩ := ok
  have a := individual u.first q g l
  have b : q*(change u.run).rank ≤ u.second.price q := individual u.second q h m
  conv_lhs at a => rw [first_eq]
  have t := Nat.add_le_add a b
  rw [← Nat.mul_add,overlap,Fintype.card_fin] at t
  exact t

theorem unit_grid (D : Square E) (d : Dyadic 0 D) : Dyadic 0 (1-D) := by
  intro i j
  obtain ⟨z,h⟩ := d i j
  refine ⟨(if i=j then 1 else 0)-z,?_⟩
  rw [Matrix.sub_apply,mul_sub,h,Matrix.one_apply]
  split <;> simp

theorem optimal (r : Run E) (d : Dyadic 0 (change r)) :
    ∃ u : Book E, u.run=r ∧ Exact u ∧ ∀ q,
      u.first.price q=q*(1-change r).rank ∧ u.second.price q=q*(change r).rank ∧
      u.total q=q*(2^E+excess r) ∧
      ∀ v : Book E, v.run=r → Exact v → u.total q ≤ v.total q := by
  have a : Dyadic 0 (r.Z-r.Zhat) := (first_eq r).symm ▸ unit_grid _ d
  let u : Book E := ⟨r,Books.pay a,Books.pay d⟩
  refine ⟨u,rfl,⟨rfl,rfl,rfl,rfl⟩,fun q => ?_⟩
  have l : u.first.price q=q*(1-change r).rank :=
    (Books.price a q).trans (congrArg (fun M : Square E => q * M.rank) (first_eq r))
  have m : u.second.price q=q*(change r).rank := Books.price d q
  have total : u.total q=q*(2^E+excess r) := by
    rw [Book.total,l,m,← Nat.mul_add,overlap,Fintype.card_fin]
    rfl
  refine ⟨l,m,total,fun v same ok => total.trans_le ?_⟩
  have h := floor v q ok
  rwa [same] at h

theorem equality_iff (r : Run E) (d : Dyadic 0 (change r)) {q : ℕ} (pos : 0<q) :
    (∃ u : Book E, u.run=r ∧ Exact u ∧ u.total q=q*2^E) ↔ change r*change r=change r := by
  have test : excess r=0 ↔ change r*change r=change r := by
    rw [excess,zero_rank,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,eq_comm]
  constructor
  · rintro ⟨u,same,ok,eq⟩
    have h := floor u q ok
    rw [same,eq] at h
    have low := Nat.le_of_mul_le_mul_left h pos
    exact test.mp (by omega)
  · intro fix
    obtain ⟨u,same,ok,c⟩ := optimal r d
    exact ⟨u,same,ok,by rw [(c q).2.2.1,test.mpr fix,add_zero]⟩

end
end VerifierLift.DefectBill
