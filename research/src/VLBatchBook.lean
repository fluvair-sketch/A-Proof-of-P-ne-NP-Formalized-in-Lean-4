import VLThirtyTwo
import VLSharpReplay

/-!
A concrete interface, not a numerical coincidence. Feed the 62 by
62 extracted matrix into the original 64 by 64 book between two
actual rectangular factors. Set the fast history to its complement.
This construction attains equality, never a strict discount.
-/
namespace VerifierLift.Zeta
noncomputable section
open PNP Replay
open scoped Classical

def order32 : Fin 62 ≃ Out 32 := Fintype.equivOfCardEq
  (by rw [Fintype.card_fin,out_card,sixty_two])

def compression (T : BatchT 32) :=
  ((test 32).read T).submatrix order32 order32

theorem compression_full : compression (full 32) = 1 := by
  rw [compression,diagonal (by decide : 0 < 32)]
  ext i j
  simp [Matrix.one_apply,order32.injective.eq_iff]

abbrev Row64 := Slot (3*2)
abbrev Up := Matrix Row64 (Fin 62) ℝ
abbrev Down := Matrix (Fin 62) Row64 ℝ
def scale : Books.Size (3*2) := ⟨29,1,rfl⟩
def orig := Books.kept scale False
def send (U : Up) (V : Down) (T : BatchT 32) := (U * compression T) * V

theorem rectangular : ∃ (U : Up) (V : Down), send U V (full 32) = orig := by
  have h := (Books.parts scale False).2.2.1
  rw [Books.lost,ite_eq_right (by simp : ¬False)] at h
  have sz : orig.rank = 62 := h
  have f := Books.factors orig
  rw [sz] at f
  obtain ⟨U,V,e⟩ := f
  exact ⟨U,V,by rw [send,compression_full,Matrix.mul_one];exact e⟩

def firstBill {U : Up} {V : Down} (links : send U V (full 32) = orig) :
    Replay.Bill (E:=3*2) orig where
  count := 1
  parts := fun _ =>
    { width := 62
      height := 0
      left := U * compression (full 32)
      right := V
      clears := by
        change Determinant.Dyadic 0 (send U V (full 32))
        rw [links]
        exact (Books.parts scale False).1 }
  G := 0
  L := 0
  identity := by
    rw [Fin.sum_univ_one,add_zero,add_zero]
    exact links.symm

theorem into_book :
    ∃ (U : Up) (V : Down) (p : Book (3*2)), send U V (full 32) = orig ∧
      p.run.F = 0 ∧ p.run.Zhat = 1 - send U V (full 32) ∧
      p.first.G = 0 ∧ p.second.G = 0 ∧ p.first.L = 0 ∧ p.second.L = 0 ∧
      ∀ q, Accurate p q ∧ p.first.price q = q*62 ∧
        p.second.price q = q*2 ∧ p.total q = q*64 := by
  obtain ⟨U,V,link⟩ := rectangular
  let Z := 1-orig
  let h := Books.history Z
  have e : h.Z - h.Zhat = orig := by
    change 1 + h.F - h.Zhat = orig
    rw [Books.run_zero,Books.run_fast,add_zero]
    exact sub_sub_cancel _ _
  have e' : h.Zhat - h.F = Z := by rw [Books.run_fast,Books.run_zero,sub_zero]
  have ok : Determinant.Dyadic 0 Z := (Books.parts scale False).2.1
  let p : Book (3*2) :=
    ⟨h,BarrierRoundTrip.LapPrice.move e (firstBill link),
      BarrierRoundTrip.LapPrice.move e' (Books.pay ok)⟩
  refine ⟨U,V,p,link,Books.run_zero Z,by rw [link];exact Books.run_fast Z,
    rfl,rfl,rfl,rfl,fun q => ?_⟩
  have fst : p.first.price q = q*62 := by
    change (∑ _ : Fin 1, (q+0)*62) = _
    rw [Fin.sum_univ_one,add_zero]
  have snd : p.second.price q = q*2 := by
    have size : Z.rank = 2 := by
      have r := (Books.parts scale False).2.2.2
      rw [Books.lost,ite_eq_right (by simp : ¬False)] at r
      exact r
    exact (Books.price ok q).trans (congrArg (q*·) size)
  refine ⟨?_,fst,snd,by rw [Book.total,fst,snd];omega⟩
  constructor
  · intro i j
    change ∃ z : ℤ, ((0:Square (3*2))+0) i j = _
    exact ⟨0,by simp⟩
  · intro i j
    change |((0:Square (3*2))+0) i j| ≤ _
    rw [add_zero,Matrix.zero_apply,abs_zero]
    positivity

theorem through_source (s : Weaving.Supply) :
    ∃ (U : Up) (V : Down) (u : ArithmeticTransfer.Joint s 2),
      u.run.F = 0 ∧ u.run.Zhat = 1-send U V (full 32) ∧
      u.precise 24 ∧ u.first.price 24 = 1488 ∧ u.second.price 24 = 48 ∧
      u.charge 24 = 1536 ∧ ∀ v : ArithmeticTransfer.Joint s 2,
        v.precise 24 → u.charge 24 ≤ v.charge 24 := by
  obtain ⟨U,V,p,_,f,z,_,_,_,_,all⟩ := into_book
  obtain ⟨ok,a,b,total⟩ := all 24
  refine ⟨U,V,BarrierRoundTrip.LapPrice.joint s p,f,z,ok,a,b,total,fun v good => ?_⟩
  change p.total 24 ≤ _
  rw [total]
  exact ArithmeticTransfer.joint_lower v (by decide) (by decide) good

end
end VerifierLift.Zeta
