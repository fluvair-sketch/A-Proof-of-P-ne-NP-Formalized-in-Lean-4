import VLBatchBook

/-!
At all original scales E = 3n, n ≥ 2, and all source lengths 1..E
a complete batch really can be placed on the first bill. Even for
an arbitrarily small fraction D(L)/2^E it cannot pay for the second.
The source length L is free in R1; L ≤ E is a sufficient range here.
-/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset
open PNP Replay
open BarrierRoundTrip.LapPrice
variable {E L q n : ℕ}

theorem count_cap (L : ℕ) : dimension L ≤ 19+2^(L/2+1) := by
  have inc : faces L ⊆ (range (L/2+1)).powerset := by
    intro s hs
    obtain ⟨c,t,eq,_,w,_⟩ := (criterion s).mp hs
    apply mem_powerset.mpr
    intro i hi
    have le := single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hi
    rw [mem_range]
    omega
  have h := Finset.card_le_card inc
  rw [card_powerset,card_range] at h
  exact Nat.add_le_add_left h _

theorem smaller (big : 6 ≤ E) (len : L ≤ E) : dimension L < 2^E := by
  have a : 19 < 2^(E-1) :=
    lt_of_lt_of_le (show 19 < 2^5 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have b : 2^(L/2+1) ≤ 2^(E-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2^(E-1)+2^(E-1) = 2^E := by
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega)]
  exact (count_cap L).trans_lt ((Nat.add_lt_add_of_lt_of_le a b).trans_eq eq)

theorem allowed (big : 6 ≤ E) (len : L ≤ E) (hq : 4*E ≤ q) :
    Enough L L q := by
  have h : L ≤ L^2 := by
    cases L with
    | zero => decide
    | succ a => rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨h,?_⟩
  have c := Nat.mul_le_mul_right (2^(2+2*L+L/14)) (Nat.mul_le_mul_left 2 (smaller big len).le)
  rw [mul_comm 2 (2^E),← pow_succ,← pow_add] at c
  exact c.trans (Nat.pow_le_pow_right (by decide) (by omega))

def inclusion (room : dimension L ≤ 2^E) : Out L ↪ Slot E :=
  (Fintype.equivFin (Out L)).toEmbedding.trans
    (Fin.castLEEmb ((out_card L).trans_le room))

def up (e : Out L ↪ Slot E) : Matrix (Slot E) (Out L) ℝ :=
  Matrix.of fun i j => if i = e j then 1 else 0
def chosen (e : Out L ↪ Slot E) : Finset (Slot E) := Finset.univ.image e
def directImage (e : Out L ↪ Slot E) : Square E :=
  up e * (test L).read (full L) * (up e).transpose

theorem slots_used (e : Out L ↪ Slot E) : (chosen e).card = dimension L := by
  rw [chosen,Finset.card_image_of_injective _ e.injective,card_univ,out_card]

theorem inserted (pos : 0 < L) (e : Out L ↪ Slot E) :
    directImage e = diagonalOn (chosen e) := by
  rw [directImage,diagonal pos,Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ chosen e
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.sum_eq_single_of_mem a (mem_univ _)]
    · have mem : e a ∈ chosen e := mem_image_of_mem _ (mem_univ _)
      simp [up,diagonalOn,mem,eq_comm]
    · intro k _ ne
      have h : e a ≠ e k := fun eq => ne (e.injective eq.symm)
      simp [up,h]
  · have off (a) : i ≠ e a := fun eq => hi (mem_image.mpr ⟨a,mem_univ _,eq.symm⟩)
    simp [up,diagonalOn,off,hi]

theorem all_scales (src : Weaving.Supply) (hn : 2 ≤ n) (pos : 0 < L) (le : L ≤ 3*n)
    (hq : 4*(3*n) ≤ q) :
    let d := dimension L
    let N := 2^(3*n)
    d < N ∧ IsLeast (costs L q) (q*d) ∧
      ∃ (e : Out L ↪ Slot (3*n)) (u : ArithmeticTransfer.Joint src n),
        u.run.F = 0 ∧ u.run.Zhat = 1 - directImage e ∧ u.precise q ∧
        u.first.price q = q*d ∧ u.second.price q = q*(N-d) ∧ u.charge q = q*N ∧
        ∀ v : ArithmeticTransfer.Joint src n, v.precise q →
          v.first.price q ≤ q*d → q*(N-d) ≤ v.second.price q := by
  have room := smaller (by omega : 6 ≤ 3*n) le
  let e := inclusion room.le
  let S := chosen e
  have d : S.card = dimension L := slots_used e
  have t : Sᶜ.card + S.card = 2^(3*n) := by rw [card_compl_add_card,Fintype.card_fin]
  have gap : Sᶜ.card = 2^(3*n)-dimension L := by omega
  have same : diagonalOn Sᶜ = 1 - directImage e := by
    rw [inserted pos,left_over]
  let u := joint src (partitionBook Sᶜ)
  obtain ⟨ok,f,z,a,b,total⟩ := on_source src Sᶜ q
  rw [show 2^(3*n)-Sᶜ.card = dimension L by omega] at a
  have ret : u.second.price q = q*(2^(3*n)-dimension L) :=
    b.trans (congrArg (q*·) gap)
  refine ⟨room,exact_cost (allowed (by omega) le hq) (by omega),e,u,f,z.trans same,
    ok,a,ret,total,fun v hv cost => ?_⟩
  exact Books.return_floor (by omega) hq v hv (Nat.sub_le _ _)
    (by rw [Nat.sub_sub_self room.le]; exact cost)

end
end VerifierLift.Zeta
