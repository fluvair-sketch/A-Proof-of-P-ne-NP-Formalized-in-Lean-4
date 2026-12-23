import VLDuoRange

/-!
Minimality among all fixed public integer arguments. Any vector
carried by at most one coordinate can be matched at the unchanged
floor with zero aggregate errors, using an integral oblique projection.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open Matrix PNP Replay Fraction
open Residue (Z emb Clear)
open Signal (I w delta)
variable {c q : ℕ} {x : Z I} {r : Run 6}

def row (c : ℕ) (j : I) : Vec 6 :=
  if j=0 then -(c:ℝ) • e 0-((c:ℝ)+1) • e 1
  else if j=1 then ((c:ℝ)+1) • e 0+(c:ℝ) • e 1
  else e 0

theorem row_int (c : ℕ) (j : I) : height 0 (row c j) := by
  have m : integral (c:ℝ) := ⟨c,by simp⟩
  have n : integral (-(c:ℝ)) := ⟨-(c:ℤ),by simp⟩
  have p : integral ((c:ℝ)+1) := ⟨(c:ℤ)+1,by simp⟩
  unfold row
  split
  · exact (times n (integer _)).sub (times p (integer _))
  split
  · exact (times p (integer _)).add (times m (integer _))
  · exact integer _

theorem pairing (c : ℕ) (j : I) : row c j ⬝ᵥ w=1 := by
  unfold row
  split_ifs <;> simp [Signal.w,add_dotProduct,sub_dotProduct,smul_dotProduct,dotProduct_sub,
    Fraction.dot] <;> ring

def selector (c : ℕ) (j : I) := vecMulVec w (row c j)

theorem projection (c : ℕ) (j : I) : selector c j*selector c j=selector c j := by
  unfold selector
  rw [mul_vecMulVec,Fraction.outer,pairing,one_smul]

theorem exact_at (c : ℕ) (i : I) (only : ∀ j, j≠i → x j=0) :
    selector c i *ᵥ emb I x=delta c *ᵥ emb I x := by
  have at' (a : Vec 6) : a ⬝ᵥ emb I x=a i*(x i:ℝ) := by
    rw [dotProduct,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rfl
    · intro j _ ne
      change a j*(x j:ℝ)=0
      rw [only j ne,Int.cast_zero,mul_zero]
  have co : row c i i = -(c:ℝ)*w i := by
    by_cases a : i=0
    · subst i;norm_num [row,Signal.w,Fraction.e]
    by_cases b : i=1
    · subst i;norm_num [row,Signal.w,Fraction.e]
    · simp [row,Signal.w,Fraction.e,a,b,Ne.symm a,Ne.symm b]
  rw [selector,Fraction.outer,delta,smul_mulVec,Fraction.outer,at',at',smul_smul,co,mul_assoc]

def supp (x : Z I) := Finset.univ.filter (fun j => x j≠0)

theorem single_coord (small : (supp x).card≤1) : ∃ i, ∀ j, j≠i → x j=0 := by
  rcases (supp x).eq_empty_or_nonempty with none|⟨i,mem⟩
  · refine ⟨0,fun j _ => ?_⟩
    by_contra a
    have h : j∈supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
    rw [none] at h
    contradiction
  · refine ⟨i,fun j n => ?_⟩
    by_contra a
    have h : j∈supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
    exact not_lt_of_ge small (Finset.one_lt_card_iff.mpr ⟨j,i,h,mem,n⟩)

theorem cheap (eq : DefectBill.change r=delta c) (hq : 7≤q) (small : (supp x).card≤1)
    (lock literal : Bool) :
    IsLeast (costs lock literal q x r) (q*64) := by
  obtain ⟨i,h⟩ := single_coord small
  let Y := selector c i
  have int : Clear 0 Y := dyad Signal.whole (row_int _ _)
  have sum := (DefectBill.projection Y).mpr (projection c i)
  rw [Fintype.card_fin] at sum
  have a := exact_quote (Residue.unit_clear.minus int) (le_refl _) q
  have b := exact_quote int (le_refl _) q
  obtain ⟨u,t,A,B,g,l,ok,cost⟩ := honest (G:=0) (L:=0) a b r
    (by rw [sub_add_cancel,add_zero,add_zero]) (fun _ _ => ⟨0,by simp⟩)
    (by intro i j;rw [Matrix.zero_apply,abs_zero];positivity)
  have point : agrees x q u := by
    refine at_point A B (by rw [t,eq]) ?_ ?_
    · rw [sub_add_cancel,sub_self,zero_mulVec,map_zero]
    · exact congrArg _ (exact_at c i h)
  have price : u.total q=q*64 := by
    simp only [Nat.zero_add,Nat.add_zero,← Nat.mul_add,sum] at cost
    exact le_antisymm cost (Window.total _ hq ok)
  refine ⟨⟨u,⟨t,ok,on_test _ point,fun _ => Or.inl g⟩,price⟩,?_⟩
  rintro p ⟨v,f,rfl⟩
  exact Window.total v hq f.2.1

theorem pair_size (n : ℕ) : (supp (point n)).card=2 := by
  have eq : supp (point n)={0,1} := by
    ext i
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton]
    by_cases a : i=0
    · subst i;simp [point,Signal.wZ,basis]
    by_cases b : i=1
    · subst i;simp [point,Signal.wZ,basis,nsmul_eq_mul];omega
    · simp [point,Signal.wZ,basis,a,b,Ne.symm b]
  rw [eq];decide

theorem minimum_support (eq : DefectBill.change r=delta 1) (hq : 7≤q) :
    IsLeast {s | ∃ y : Z I, (supp y).card=s ∧ q*64∉costs false true q y r} 2 := by
  have no : q*64∉costs false true q (point 4) r := by
    intro a
    have h := (range eq hq (show 1<q by omega) true).1.2 a
    omega
  refine ⟨⟨point 4,pair_size _,no⟩,?_⟩
  rintro s ⟨y,rfl,notcheap⟩
  by_contra! ne
  exact notcheap (cheap eq hq (show (supp y).card≤1 by omega) false true).1

end
end VerifierLift.Duo
