import PNP.ArithmeticTransfer
import GateSeries
import GateLift

/-!
# From a binary transfer table to the original two bills

No new allowance on endpoints, height, precision, or the number of replays.
Use one independent source block (E = 3, eight indices) at precision 12.
Neither the gate count nor the existence of a cheap solver is assumed by the
construction; the final obstruction is conditional on the supplied factors.
-/
namespace GateTensor
open PNP PNP.Replay PNP.ArithmeticTransfer
open GateSeries (replay power_div preserve)
noncomputable section

private def oneStep (M : Square 3) : History 3 := ⟨1, fun _ => M⟩

private theorem oneValue (M : Square 3) : (oneStep M).value = M := by
  change (∑ _i : Fin 1, M) = M
  rw [Fin.sum_univ_one]

/-- Common replay F = R - I, common replacement Zhat = RD + RB. -/
def schedule (D B : Square 3) (q : ℕ) : Run 3 :=
  ⟨oneStep (replay D q - 1), oneStep (replay D q * D + replay D q * B)⟩

/-- Left multiplication of a paid factor by the geometric replay. -/
def advance (D : Square 3) (A : Piece 3) (q : ℕ)
    (hd : Determinant.Divisible 1 D) (ha : A.height = 0) : Piece 3 where
  width := A.width
  height := 0
  left := replay D q * A.left
  right := A.right
  clears := by
    rw [Matrix.mul_assoc]
    exact preserve D A.matrix q hd (ha ▸ A.clears)

private theorem app (D : Square 3) (A : Piece 3) (q : ℕ)
    (hd : Determinant.Divisible 1 D) (ha : A.height = 0) :
    (advance D A q hd ha).matrix = replay D q * A.matrix := by
  exact Matrix.mul_assoc (replay D q) A.left A.right

private def firstBill (A B : Piece 3) (D : Square 3) (q : ℕ) (hd : Determinant.Divisible 1 D)
    (ha : A.height = 0) (h : D = 1 - (A.matrix + B.matrix)) :
    Bill (E:=3) ((schedule D B.matrix q).Z - (schedule D B.matrix q).Zhat) where
  count := 1
  parts := fun _ => advance D A q hd ha
  G := 0
  L := 0
  identity := by
    simp only [Run.Z, Run.Zhat, schedule, oneValue, Fin.sum_univ_one, app, add_zero]
    rw [add_comm 1, sub_add_cancel]
    exact (GateSeries.identity D A.matrix B.matrix q h).1

private def secondBill (A B : Piece 3) (D : Square 3) (q : ℕ) (hd : Determinant.Divisible 1 D)
    (hb : B.height = 0) (h : D = 1 - (A.matrix + B.matrix)) :
    Bill (E:=3) ((schedule D B.matrix q).Zhat - (schedule D B.matrix q).F) where
  count := 1
  parts := fun _ => advance D B q hd hb
  G := D ^ q
  L := 0
  identity := by
    simp only [Run.F, Run.Zhat, schedule, oneValue, Fin.sum_univ_one, app, add_zero]
    exact (GateSeries.identity D A.matrix B.matrix q h).2

/-- The two terms may be unequal in width. Each real error vanishes separately. -/
theorem book_of_even (A B : Piece 3) (q : ℕ) (ha : A.height = 0) (hb : B.height = 0)
    (hd : Determinant.Divisible 1 (1 - (A.matrix + B.matrix))) :
    ∃ u : Book 3, Accurate u q ∧ u.total q = q * (A.width + B.width) := by
  let D : Square 3 := 1 - (A.matrix + B.matrix)
  let u : Book 3 := ⟨schedule D B.matrix q,firstBill A B D q hd ha rfl,
    secondBill A B D q hd hb rfl⟩
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · change Determinant.Divisible q (0 + D ^ q)
    rw [zero_add]; exact power_div D q hd
  · intro i j
    change |((0 : Square 3) + 0) i j| ≤ _
    rw [add_zero,Matrix.zero_apply,abs_zero]
    positivity
  · change (∑ _i : Fin 1, (q + 0) * A.width) +
      (∑ _i : Fin 1, (q + 0) * B.width) = _
    simp [Nat.mul_add]

/-- Transport a real ledger to the actual tensor from any one legal supply.
Nothing in this operation manufactures a useful supply or a narrow factor. -/
theorem joint_of_book (s : Weaving.Supply) (u : Book 3) (q : ℕ) (hu : Accurate u q) :
    ∃ v : Joint s 1, v.precise q ∧ v.charge q = u.total q := by
  let v : Joint s 1 := {
    run := u.run
    first := {
      count := u.first.count
      parts := u.first.parts
      G := u.first.G
      L := u.first.L
      identity := by
        exact (congrArg (fun M : Square 3 => M + u.run.F - u.run.Zhat)
          (KernelTensor.matrix_eq s.legal 1)).trans u.first.identity
    }
    second := u.second
  }
  exact ⟨v,hu,rfl⟩

/-- No rank contradiction is used to produce the ledger. It exists also in the
break-even case m=7. The input equation is in F₂, the two bills are over ℝ. -/
theorem replay_table {m : ℕ} (L : Matrix (Fin 8) (Fin (m+1)) (ZMod 2))
    (R : Matrix (Fin (m+1)) (Fin 8) (ZMod 2)) (h : L * R = 1) (q : ℕ) :
    ∃ u : Book 3, Accurate u q ∧ u.total q = q * (m+1) := by
  obtain ⟨A,B,ha,hb,hwa,hwb,hd⟩ := GateLift.lift L R h
  obtain ⟨u,hu,price⟩ := book_of_even A B q ha hb hd
  rw [hwa,hwb,Nat.add_comm 1 m] at price
  exact ⟨u,hu,price⟩

theorem real_obstruction {m : ℕ} (L : Matrix (Fin 8) (Fin (m+1)) (ZMod 2))
    (R : Matrix (Fin (m+1)) (Fin 8) (ZMod 2)) (h : L * R = 1) : 7 ≤ m := by
  obtain ⟨u,hu,price⟩ := replay_table L R h 12
  have hp := total_lower u (by decide) (by decide) hu
  rw [price] at hp
  omega

/-- Conditional strict input to the original R1, at the original precise type. -/
theorem joint_discount (s : Weaving.Supply) {m : ℕ} (hm : m ≤ 6)
    (L : Matrix (Fin 8) (Fin (m+1)) (ZMod 2))
    (R : Matrix (Fin (m+1)) (Fin 8) (ZMod 2)) (h : L * R = 1) :
    ∃ u : Joint s 1, u.precise 12 ∧ u.charge 12 < 12 * 2^(3*1) := by
  obtain ⟨v,hv,hp⟩ := replay_table L R h 12
  obtain ⟨u,hu,hc⟩ := joint_of_book s v 12 hv
  refine ⟨u,hu,?_⟩
  rw [hc,hp]
  omega
end
end GateTensor
