import FWBlindCorner
import OwnPortFactor

/-! On a prescribed history, allocate any subset of coordinates to
    the second bill.  Both paid matrices are genuine diagonal pieces.
    All changes to the nominal target are absorbed by opposite G terms. -/
namespace FinalWeave.Allocate
open PNP.Replay
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open CoastlineQ.Own.Port (diag diagPiece diag_compl diagPiece_matrix)
noncomputable section

variable {E u : ℕ} {s : Supply}

private def post (X : Square E) (S : Finset (Slot E)) : Bill X where
  count := 1
  parts := fun _ => diagPiece S
  G := X - diag S
  L := 0
  identity := by
    rw [Fin.sum_univ_one,diagPiece_matrix,add_zero]
    abel

private theorem post_price (X : Square E) (S : Finset (Slot E)) (q : ℕ) :
    (post X S).price q=q*S.card := by
  change (∑ _ : Fin 1, (q+0)*S.card) = _
  rw [Fin.sum_univ_one,Nat.add_zero]

def allocate (s : Supply) (r : Run (3*u)) (S : Finset (Slot (3*u))) : Joint s u :=
  ⟨r, post _ Sᶜ, post _ S⟩

theorem invoice (s : Supply) (r : Run (3*u)) (S : Finset (Slot (3*u))) (q : ℕ) :
    let w := allocate s r S
    w.precise q ∧ w.charge q=q*2^(3*u) ∧ w.first.price q=q*Sᶜ.card ∧
    w.second.price q=q*S.card := by
  have zero : (allocate s r S).first.G+(allocate s r S).second.G=0 := by
    change PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat-diag Sᶜ+
      (r.Zhat-r.F-diag S)=0
    rw [PNP.KernelTensor.matrix_eq s.legal,←diag_compl]
    abel
  have a : (allocate s r S).first.price q=q*Sᶜ.card := post_price _ _ _
  have b : (allocate s r S).second.price q=q*S.card := post_price _ _ _
  refine ⟨⟨?_,?_⟩,?_,a,b⟩
  · rw [zero]
    exact fun _ _ => ⟨0,by simp⟩
  · intro i j
    change |((0 : Square (3*u))+0) i j|≤_
    simp
  rw [Joint.charge,a,b,←Nat.mul_add,Nat.add_comm Sᶜ.card,
    Finset.card_add_card_compl,Fintype.card_fin]

private theorem reduced_diag (S : Finset (Slot E)) (a b : Slot E) :
    Rank.reduce (Paid.cleared (diagPiece S)) a b =
      if a=b ∧ a∈S then 1 else 0 := by
  have e := Paid.clears (diagPiece S) a b
  rw [show (diagPiece S).height=0 from rfl,pow_zero,one_mul,
      diagPiece_matrix,diag,Matrix.of_apply] at e
  have i : Paid.cleared (diagPiece S) a b = if a=b ∧ a∈S then 1 else 0 := by
    split <;> rename_i h
    · rw [ite_eq_left h] at e
      exact_mod_cast e.symm
    rw [ite_eq_right h] at e
    exact_mod_cast e.symm
  simp [Rank.reduce,i,apply_ite]

theorem invisible (s : Supply) (r : Run (3*u)) (S : Finset (Slot (3*u)))
    (v : Paid.Vec (3*u)) (small : ∀ i, i ∉ S → v i=0) :
    Paid.signal (allocate s r S).toBook.first v=0 := by
  funext i a
  change (Rank.reduce (Paid.cleared (diagPiece Sᶜ))).mulVec v a=0
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro b _
  rw [reduced_diag]
  split
  · rename_i h
    obtain ⟨rfl,hit⟩ := h
    rw [small _ (Finset.mem_compl.mp hit),mul_zero]
  exact zero_mul _

theorem fixed_price (pos : 0<u) (r : Run (3*u)) (i j : Slot (3*u)) (ne : i≠j) :
    ∃ w : Joint s u, w.run=r ∧
      Paid.signal w.toBook.first (Mask.pin i + Mask.pin j)=0 ∧
      0<2^(3*u)-2 ∧ ∀ q, w.precise q ∧ w.charge q=q*2^(3*u) ∧
        w.first.price q=q*(2^(3*u)-2) ∧ w.second.price q=q*2 := by
  let S : Finset (Slot (3*u)) := {i,j}
  have t : S.card=2 := by simp [S,ne]
  have large : 8≤(2:ℕ)^(3*u) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤3*u)
  refine ⟨allocate s r S,rfl,invisible s r S _ ?_,by omega,fun q => ?_⟩
  · intro k h
    have sep : k≠i ∧ k≠j := by simpa [S] using h
    simp [Mask.pin,sep.1,sep.2]
  obtain ⟨ok,total,a,b⟩ := invoice s r S q
  rw [Finset.card_compl,Fintype.card_fin,t] at a
  rw [t] at b
  exact ⟨ok,total,a,b⟩

theorem fixed (pos : 0<u) (r : Run (3*u)) (i j : Slot (3*u)) (ne : i≠j) :
    ∃ w : Joint s u, w.run=r ∧ Paid.signal w.toBook.first (Mask.pin i + Mask.pin j)=0 ∧
      ∀ q, w.precise q ∧ w.charge q=q*2^(3*u) := by
  obtain ⟨w,run,hidden,_,check⟩ := fixed_price (s:=s) pos r i j ne
  exact ⟨w,run,hidden,fun q => ⟨(check q).1,(check q).2.1⟩⟩

end
end FinalWeave.Allocate

#print axioms FinalWeave.Allocate.invoice
#print axioms FinalWeave.Allocate.invisible
#print axioms FinalWeave.Allocate.fixed_price
#print axioms FinalWeave.Allocate.fixed
