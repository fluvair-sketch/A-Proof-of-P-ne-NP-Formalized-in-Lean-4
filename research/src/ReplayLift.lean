import LiftSplit
import ActualBook
import LapPartition

/-! The genuine, dimension-preserving connection to the original two
bills. The fast history consists of precisely the missing matrix, not
a new matrix optimized independently for the second bill. -/
namespace VerifierLift.Books
noncomputable section
open PNP Replay Determinant
open VerifierLift.Blocks
open scoped Classical
variable {E n q : ℕ}

structure Size (E : ℕ) where
  d : ℕ
  h : ℕ
  count : 2*d + 6*h = 2^E

def fit (hE : 1 ≤ E) : Size E :=
  ⟨2^E / 2 - 3 * (2^E / 40),2^E / 40,by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hE
    rw [hk,add_comm 1 k,pow_succ]
    omega⟩

theorem contains (hE : 1 ≤ E) :
    (fit hE).d = 17 * (fit hE).h + (2^E % 40)/2 := by
  unfold fit
  dsimp
  omega

def order (s : Size E) : Slot E ≃ Rows (Fin s.d) (Fin s.h) :=
  Fintype.equivOfCardEq (by
    simp only [Slot,Rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have := s.count
    omega)

/-- No padding of the final matrix: the choice of passive coordinates
is made before forming the same Koszul matrix as in the local proof. -/
def kept (s : Size E) (p : Prop) : Square E :=
  (mapM A B C (panel (Fin s.d) (Fin s.h) p)).submatrix (order s) (order s)

def lost (s : Size E) (p : Prop) := if p then 0 else 2*s.h

theorem parts (s : Size E) (p : Prop) :
    Dyadic 0 (kept s p) ∧ Dyadic 0 (1 - kept s p) ∧
    (kept s p).rank = 2^E - lost s p ∧ (1 - kept s p).rank = lost s p := by
  have eq1 : ((1 : Matrix (Rows (Fin s.d) (Fin s.h)) _ ℝ).submatrix (order s) (order s)) =
      (1 : Square E) := by
    ext i j
    simp [Matrix.one_apply,(order s).injective.eq_iff]
  have eqK : kept s p = if p then 1 else (idle (Fin s.d) (Fin s.h)).submatrix (order s) (order s) := by
    by_cases hp : p
    · have eq : panel (Fin s.d) (Fin s.h) p = panel (Fin s.d) (Fin s.h) True :=
        congrArg (panel (Fin s.d) (Fin s.h)) (propext (iff_true_intro hp))
      rw [kept,eq,full,eq1,ite_eq_left hp]
    · have eq : panel (Fin s.d) (Fin s.h) p = panel (Fin s.d) (Fin s.h) False :=
        congrArg (panel (Fin s.d) (Fin s.h)) (propext (iff_false_intro hp))
      rw [kept,eq,ite_eq_right hp]
      rfl
  rw [eqK,lost]
  split
  · rw [sub_self, Matrix.rank_one, Matrix.rank_zero,Fintype.card_fin,Nat.sub_zero]
    refine ⟨?_,?_,rfl,rfl⟩
    · intro i j
      by_cases e : i = j
      · exact ⟨1,by rw [pow_zero,one_mul,Matrix.one_apply,ite_eq_left e,Int.cast_one]⟩
      · exact ⟨0,by rw [pow_zero,one_mul,Matrix.one_apply,ite_eq_right e,Int.cast_zero]⟩
    · exact fun _ _ => ⟨0,by simp⟩
  · have eq2 : 1 - (idle (Fin s.d) (Fin s.h)).submatrix (order s) (order s) =
        (1 - idle (Fin s.d) (Fin s.h)).submatrix (order s) (order s) := by
      ext i j
      simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,(order s).injective.eq_iff]
    rw [eq2,Matrix.rank_submatrix,Matrix.rank_submatrix,ranks.1,ranks.2]
    refine ⟨fun i j => idle_integral (order s i) (order s j),
      fun i j => complement_integral (order s i) (order s j),?_,?_⟩
    · simp only [Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      have := s.count
      omega
    · rw [Fintype.card_fin]

theorem actual (s : Size E) (p : Prop) :
    ∃ u : Book E, u.run.F = 0 ∧ u.run.Zhat = 1 - kept s p ∧
      u.first.G = 0 ∧ u.second.G = 0 ∧ u.first.L = 0 ∧ u.second.L = 0 ∧
      ∀ q, Accurate u q ∧ u.first.price q = q*(2^E-lost s p) ∧
        u.second.price q = q*lost s p ∧ u.total q = q*2^E := by
  obtain ⟨left,right,fst,snd⟩ := parts s p
  have eq : 1 - (1 - kept s p) = kept s p := sub_sub_cancel _ _
  obtain ⟨u,hu,hz,g₁,g₂,l₁,l₂,charges⟩ := settle (1-kept s p) (by rw [eq];exact left) right
  refine ⟨u,hu,hz,g₁,g₂,l₁,l₂,fun q => ?_⟩
  obtain ⟨acc,a,b⟩ := charges q
  rw [eq,fst] at a
  rw [snd] at b
  have le : lost s p ≤ 2^E := by
    have := s.count
    unfold lost
    split <;> omega
  exact ⟨acc,a,b,by rw [Book.total,a,b,← Nat.mul_add,Nat.sub_add_cancel le]⟩

theorem attach (src : Weaving.Supply) (s : Size (3*n)) (p : Prop) :
    ∃ u : ArithmeticTransfer.Joint src n, u.run.F = 0 ∧ u.run.Zhat = 1 - kept s p ∧
      ∀ q, u.precise q ∧ u.first.price q = q*(2^(3*n)-lost s p) ∧
        u.second.price q = q*lost s p ∧ u.charge q = q*2^(3*n) := by
  obtain ⟨v,f,z,_,_,_,_,proof⟩ := actual s p
  exact ⟨BarrierRoundTrip.LapPrice.joint src v,f,z,proof⟩

/-- Even if another pair is allowed to use nonzero errors and different
pieces, the exact amount saved by the first bill must still be paid. -/
theorem return_floor {src : Weaving.Supply} (hn : 0 < n) (hq : 4*(3*n) ≤ q)
    (u : ArithmeticTransfer.Joint src n) (hu : u.precise q)
    {t : ℕ} (le : t ≤ 2^(3*n)) (h : u.first.price q ≤ q*(2^(3*n)-t)) :
    q*t ≤ u.second.price q := by
  have lo := ArithmeticTransfer.joint_lower u hn hq hu
  unfold ArithmeticTransfer.Joint.charge at lo
  have sum : q*(2^(3*n)-t) + q*t = q*2^(3*n) := by rw [← Nat.mul_add,Nat.sub_add_cancel le]
  omega

theorem sixty_four (p : Prop) :
    ∃ u : Book (3*2), Accurate u 24 ∧ u.run.Zhat = 1-kept (fit (by decide : 1 ≤ 3*2)) p ∧
      u.first.price 24 = (if p then 1536 else 1488) ∧
      u.second.price 24 = (if p then 0 else 48) ∧ u.total 24 = 1536 := by
  obtain ⟨u,_,z,_,_,_,_,charges⟩ := actual (fit (by decide : 1 ≤ 3*2)) p
  obtain ⟨h,a,b,t⟩ := charges 24
  refine ⟨u,h,z,?_,?_,t⟩
  · rw [a,lost]
    split <;> rfl
  · rw [b,lost]
    split <;> rfl

end
end VerifierLift.Books
