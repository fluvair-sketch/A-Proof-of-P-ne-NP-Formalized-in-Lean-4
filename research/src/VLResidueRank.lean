import VLAlignedBook

/-! A directly checkable rank condition for the actual four errors.
Even after removing arbitrary independent multiples of 2^q from both
error totals, rank b can save at most b dimensions. Both restricted
minima coincide with the residue frontier on the aligned inputs. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
open VerifierLift.Lattice (Big Small Cube table used)
variable {E q b n k s : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def stack (A B : Square E) : Matrix (Slot E ⊕ Slot E) (Slot E) ℝ :=
  Matrix.of (Sum.elim A B)

def firstError (u : Book E) := u.first.G+u.first.L
def secondError (u : Book E) := u.second.G+u.second.L

def rawRank (u : Book E) := (stack (firstError u) (secondError u)).rank

def Adjusted (u : Book E) (q b : ℕ) :=
  ∃ M N : Square E, Determinant.Divisible q M ∧ Determinant.Divisible q N ∧
    (stack (firstError u-M) (secondError u-N)).rank ≤ b

theorem adjust (u : Book E) (q : ℕ) (h : rawRank u ≤ b) : Adjusted u q b := by
  have z : Determinant.Divisible q (0 : Square E) := fun i j => ⟨0,by simp⟩
  exact ⟨0,0,z,z,by rw [sub_zero,sub_zero];exact h⟩

theorem clear_stack {A B : Square E} {p r : ℕ} (a : Clear p A) (h : Clear r B) :
    Clear (r+p) (stack A B) := by
  rintro (i|i) j
  · exact a.plus r i j
  · rw [Nat.add_comm];exact h.plus p i j

theorem together (u : Book E) (integer : Clear 0 (DefectBill.change u.run))
    (h : Adjusted u q b) : Retains u q b := by
  obtain ⟨M,N,g1,g2,r⟩ := h
  obtain ⟨p,a⟩ := (pay u.first q).1
  obtain ⟨l,c⟩ := (pay u.second q).1
  have z : Clear 0 (u.run.Z-u.run.Zhat) := by
    rw [DefectBill.first_eq];exact DefectBill.unit_grid _ integer
  have f : Clear (p+0) (firstError u) := by
    rw [firstError,← relation];exact z.minus a
  have s : Clear (l+0) (secondError u) := by
    rw [secondError,← relation];exact integer.minus c
  have both := clear_stack (f.minus (big g1).1) (s.minus (big g2).1)
  apply from_kernel u both _ r
  intro w zero
  have left : act (firstError u-M) w=0 := funext fun i => congrFun zero (.inl i)
  have right : act (secondError u-N) w=0 := funext fun i => congrFun zero (.inr i)
  have u1 : send q (firstError u-M) w=0 := by rw [send,LinearMap.comp_apply,left,map_zero]
  have u2 : send q (secondError u-N) w=0 := by rw [send,LinearMap.comp_apply,right,map_zero]
  rw [sub_send,(big g1).2,sub_zero] at u1
  rw [sub_send,(big g2).2,sub_zero] at u2
  exact ⟨u1,u2⟩

theorem rank_cap (C : Square E) : (stack (-C) C).rank ≤ C.rank := by
  let P : Matrix (Slot E ⊕ Slot E) (Slot E) ℝ := stack (-1) 1
  have e : P*C=stack (-C) C := by
    ext (i|i) j
    · change (∑ k, (-1 : Square E) i k*C k j) = (-C) i j
      rw [← Matrix.mul_apply,Matrix.neg_mul,Matrix.one_mul]
    · change (∑ k, (1 : Square E) i k*C k j) = C i j
      rw [← Matrix.mul_apply,Matrix.one_mul]
  rw [← e]
  exact Matrix.rank_mul_le_right _ _

/-- The same minimum for a rank bound on the real stacked errors, a
rank bound after independently removing modular multiples, or a lower
bound on the number of retained residue classes. -/
theorem rank_frontier (parent : Weaving.Supply) (e : Slot (3*s) ≃ Port D (Big n k))
    (V : Cube n → Prop) (A : Finset (Small n k)) (hq : 3*s+1≤q) (b : ℕ) :
    let cost := q*(2^(3*s)+(used V A-b))
    let range' := fun P : Book (3*s) → Prop => {p |
      ∃ u : ArithmeticTransfer.Joint parent s, u.run=run e V A ∧ u.precise q ∧
        P u.toBook ∧ u.charge q=p}
    IsLeast (range' (fun u => rawRank u≤b)) cost ∧
    IsLeast (range' (fun u => Adjusted u q b)) cost ∧
    IsLeast (range' (fun u => Retains u q b)) cost := by
  obtain ⟨v,rv,l,r,g,c,fees⟩ := frontier e V A b
  have h : rawRank v ≤ b := by
    rw [rawRank,firstError,secondError,l,r,add_zero,add_zero,g]
    exact (rank_cap _).trans c
  let z := LapPrice.joint parent v
  have rz : z.run=run e V A := rv
  have plain : rawRank z.toBook ≤ b := h
  have ok : z.precise q := (fees q).1
  have p : z.charge q=q*(2^(3*s)+(used V A-b)) := (fees q).2.2.2.2.1
  have lower (u : ArithmeticTransfer.Joint parent s) (same : u.run=run e V A)
      (acc : u.precise q) (adj : Adjusted u.toBook q b) :
      q*(2^(3*s)+(used V A-b)) ≤ u.charge q := by
    have rel : u.toBook.run=run e V A := same
    have d : Clear 0 (DefectBill.change u.toBook.run) := by
      rw [rel,(real_slices _ _ _).2.2];exact clear_pack _ (Lattice.thin _ _)
    exact floor _ _ _ u.toBook rel hq acc (together _ d adj)
  refine ⟨⟨⟨z,rz,ok,plain,p⟩,?_⟩,⟨⟨z,rz,ok,adjust _ q plain,p⟩,?_⟩,(original parent e V A hq).2 b⟩
  · rintro _ ⟨u,same,acc,lo,rfl⟩;exact lower u same acc (adjust _ q lo)
  · rintro _ ⟨u,same,acc,lo,rfl⟩;exact lower u same acc lo

end
end VerifierLift.Residue
