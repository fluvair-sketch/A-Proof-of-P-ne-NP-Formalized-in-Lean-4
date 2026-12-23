import NaturalLimit

/-! Stack the fixed 64-cell test over an m-bit existential index.
Each slice has a fresh n-bit witness table on all 64 cells. -/
namespace BarrierRoundTrip.Stack
open Weave.OddCube
open scoped Classical
noncomputable section

set_option synthInstance.maxSize 1024

abbrev Tables (m n : ℕ) := ProjectedDensity.Witness m → ProjectedDensity.Table n

def accepts {m n : ℕ} (f : Filling) (T : Tables m n) : Prop :=
  ∃ a, LocalNatural.total f (ProjectedDensity.project (T a)) = 1

abbrev Good (f : Filling) (m n : ℕ) := {T : Tables m n // accepts f T}
variable {f : Filling}

private def partition (f : Filling) (m n : ℕ) :
    {T : Tables m n // ¬accepts f T} ≃
      (ProjectedDensity.Witness m → {t : ProjectedDensity.Table n //
        ¬LocalNatural.total f (ProjectedDensity.project t) = 1}) where
  toFun T a := ⟨T.val a,fun hit => T.property ⟨a,hit⟩⟩
  invFun g := ⟨fun a => (g a).val,fun ⟨a,hit⟩ => (g a).property hit⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem width (m : ℕ) : Fintype.card (ProjectedDensity.Witness m) = 2^m := by
  change Fintype.card (Fin m → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem total_count (m n : ℕ) :
    Fintype.card (Tables m n) = Fintype.card (ProjectedDensity.Table n) ^ (2^m) := by
  change Fintype.card (ProjectedDensity.Witness m → ProjectedDensity.Table n) = _
  rw [Fintype.card_fun,width]

/-- Independent slice addresses make rejection a direct product. -/
theorem exact_count (f : Filling) (m n : ℕ) :
    Fintype.card (Good f m n) =
      Fintype.card (ProjectedDensity.Table n) ^ (2^m) -
      (Fintype.card (ProjectedDensity.Table n) - Fintype.card (ProjectedDensity.Accepted f n)) ^
        (2^m) := by
  have rejected := Fintype.card_congr (partition f m n)
  rw [Fintype.card_fun,width,Fintype.card_subtype_compl,
      Fintype.card_subtype_compl] at rejected
  have le : Fintype.card (Good f m n) ≤ Fintype.card (Tables m n) :=
    Fintype.card_subtype_le (accepts f)
  rw [← total_count m n, ← rejected, Nat.sub_sub_self le]

private theorem union_bound (a b v w t : ℕ) (le : b ≤ a) (base : b*v ≤ a*w) :
    (a^t - (a-b)^t)*v ≤ a^t * (t*w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prev : (a-b)^t ≤ a^t := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    have split : a^(t+1) - (a-b)^(t+1) = (a^t-(a-b)^t)*a + (a-b)^t*b := by
      apply (Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left (Nat.sub_le _ _) _)).mpr
      rw [Nat.pow_succ,Nat.pow_succ,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le,
          ← Nat.add_mul,Nat.sub_add_cancel prev]
    rw [split,Nat.add_mul,Nat.succ_mul,Nat.pow_succ,Nat.mul_add]
    apply Nat.add_le_add
    · rw [Nat.mul_right_comm,Nat.mul_right_comm (a^t)]
      exact Nat.mul_le_mul_right a ih
    · rw [Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul prev base

theorem density_bound (hf : Odd f) (m n : ℕ) :
    Fintype.card (Good f m n) * 2^(8*2^n) ≤ Fintype.card (Tables m n) * 2^(m+24) := by
  rw [exact_count,total_count,Nat.pow_add]
  exact union_bound _ _ _ _ _ (Fintype.card_subtype_le _) (ProjectedDensity.density_bound hf n)

theorem small_of_budget (hf : Odd f) (m n c : ℕ)
    (budget : m+24+c*(m+n+6) < 8*2^n) :
    Fintype.card (Good f m n) * 2^(c*(m+n+6)) < Fintype.card (Tables m n) := by
  have base := Nat.mul_le_mul_right (2^(c*(m+n+6))) (density_bound hf m n)
  have strict := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (a:=2) (by decide) budget)
    (Fintype.card_pos (α:=Tables m n))
  rw [Nat.pow_add 2 (m+24),← Nat.mul_assoc] at strict
  rw [Nat.mul_right_comm (Fintype.card (Good f m n))] at base
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt base strict)

private theorem growth (b d : ℕ) : ∃ N, ∀ n ≥ N, b*n^d < 2^n := by
  let t := d+1+6+3*d+b
  refine ⟨(d+1)*t,fun n large => ?_⟩
  let q := n/(d+1)
  have qbig : t ≤ q := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr
    ((Nat.mul_comm t (d+1)).trans_le large)
  have lo : (d+1)*q ≤ n := Nat.mul_div_le _ _
  have hi : n < (d+1)*(q+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos d)
  unfold t at qbig
  have term : n ≤ 2^(q+3) := by
    have gap := NaturalLimit.exponent (d+1) q (by omega)
    have monotone := Nat.mul_le_mul_left (d+1) (show q+1 ≤ q+6 by omega)
    rw [Nat.pow_add]
    omega
  calc
    b*n^d ≤ 2^b * (2^(q+3))^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left term _)
    _ = 2^(b+(q+3)*d) := by rw [Nat.pow_add 2 b,Nat.pow_mul]
    _ < 2^n := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [Nat.add_mul,Nat.mul_comm q d]
      rw [Nat.succ_mul] at lo
      omega

/-- Any fixed polynomial growth rate for the outer address still fails
every inverse-polynomial threshold in the full truth-table length. -/
theorem small_poly (hf : Odd f) (m : ℕ → ℕ)
    (poly : ∃ d N : ℕ, ∀ n ≥ N, m n ≤ n^d) :
    ∀ c : ℕ, ∃ b : ℕ, ∀ n ≥ b,
      Fintype.card (Good f (m n) n) * 2^(c*(m n+n+6)) < Fintype.card (Tables (m n) n) := by
  obtain ⟨d,N,cap⟩ := poly
  intro c
  obtain ⟨s,gap⟩ := growth (25+c*8) (d+1)
  refine ⟨max 1 (max N s), fun n hn => small_of_budget hf _ _ _ ?_⟩
  have large := gap n (by omega)
  have below : m n ≤ n^(d+1) := (cap n (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have nb : n ≤ n^(d+1) := by
    simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right (n:=n) (by omega) (show 1 ≤ d+1 by omega))
  have upper : m n+n+6 ≤ 8*n^(d+1) := by omega
  have prices := Nat.mul_le_mul_left c upper
  rw [Nat.add_mul,Nat.mul_assoc c] at large
  omega

/-- A family of linear size independent of the number of slices. The
outer m-bit address is ignored and every slice already passes. -/
def E (m n : ℕ) : Tables m n := fun _ => ProjectedDensity.E n

theorem simple_accepts (hf : Odd f) (m n : ℕ) : accepts f (E m n) :=
  ⟨fun _ => false,ProjectedDensity.simple_accepts hf n⟩

end
end BarrierRoundTrip.Stack

#print axioms BarrierRoundTrip.Stack.exact_count
#print axioms BarrierRoundTrip.Stack.density_bound
#print axioms BarrierRoundTrip.Stack.small_of_budget
#print axioms BarrierRoundTrip.Stack.small_poly
#print axioms BarrierRoundTrip.Stack.simple_accepts
