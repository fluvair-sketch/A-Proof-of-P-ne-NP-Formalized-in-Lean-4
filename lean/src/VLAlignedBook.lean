import VLExplicitBook
import VLAlignedSize

/-! The same actual slices simultaneously serve the three-slice
problem and the unchanged Replay/Joint types, at a common precision. -/
namespace VerifierLift.Aligned
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
open VerifierLift.Lattice (Cube)
variable {a t q : ℕ}

def bits (t a : ℕ) := 4*E t a + Lattice.bits (dim a) (k t a)
def signal (t : ℕ) (V : Cube a → Prop) :=
  Lattice.table (pad V) (Finset.univ : Finset (Row t a))
def object (t : ℕ) (V : Cube a → Prop) := Pencil.encode (Fin 0) (signal t V)
def history (t : ℕ) (V : Cube a → Prop) :=
  Residue.run (order t a) (pad V) (Finset.univ : Finset (Row t a))

theorem precision (t a : ℕ) :
    0 < scale t a ∧ 4*(3*scale t a) ≤ bits t a ∧ E t a+1 ≤ bits t a := by
  have h := (radix t a).2.2
  unfold bits E
  omega

theorem legal (t a : ℕ) :
    Lattice.Safe (N t a) (Lattice.bound (dim a) (k t a)) (bits t a) := by
  have h := Lattice.safe (n:=dim a) (k:=k t a)
    (Nat.le_add_left (Lattice.bits (dim a) (k t a)) (4*E t a))
  have le : N t a ≤ Lattice.dim (dim a) (k t a) := by rw [size,Lattice.dim];omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) _))).trans h

theorem price (t : ℕ) (V : Cube a → Prop) :
    (object t V Pencil.c).rank=N t a ∧
    IsLeast {r | Width (object t V) r} (N t a+excess t V) ∧
    IsLeast {m | Pay (object t V) (bits t a) m} (bits t a*(N t a+excess t V)) := by
  have sz : Fintype.card (Port (Fin 0) (Lattice.Big (dim a) (k t a)))=N t a := card t a
  obtain ⟨_,h,g⟩ := Lattice.exact_box (D:=Fin 0) (pad V)
    (Finset.univ : Finset (Row t a))
  rw [sz,used] at h g
  exact ⟨(Pencil.unipotent _).2.trans sz,h,g _ (legal t a)⟩

theorem same_data (t : ℕ) (V : Cube a → Prop) :
    (history t V).F=(object t V Pencil.a).submatrix (order t a) (order t a) ∧
    (history t V).Zhat=(object t V Pencil.c).submatrix (order t a) (order t a) ∧
    DefectBill.change (history t V) = Residue.pack (order t a) (signal t V) :=
  Residue.real_slices _ _ _

theorem payments (t : ℕ) (V : Cube a → Prop) (hq : E t a+1≤q) :
    Residue.both (history t V) q (excess t V) ∧
    ∀ b, IsLeast {p | ∃ v : Book (E t a), v.run=history t V ∧ Accurate v q ∧
        Residue.Retains v q b ∧ v.total q=p} (q*(N t a+(excess t V-b))) := by
  have h := Residue.estimates (order t a) (pad V) (Finset.univ : Finset (Row t a)) hq
  rw [used] at h
  exact h

theorem canonical (t : ℕ) (V : Cube a → Prop) (hq : E t a+1≤q) :
    let u := Residue.fixed (history t V)
    Accurate u q ∧ u.total q=q*N t a ∧
    Nat.card (Residue.shared q u)=2^(q*(N t a-excess t V)) := by
  have g := (Residue.fixed_spec (history t V)).2.2.2.2.2 q
  have h := Residue.fixed_peak (order t a) (pad V) (Finset.univ : Finset (Row t a)) hq
  rw [used] at h
  exact ⟨g.1,g.2.2.2.1,h⟩

/-- The cost of keeping the whole residue domain is exactly the
three-slice optimum. With no retention restriction one explicit
book always pays qN, and maximizes the remaining domain. -/
theorem joined (parent : Weaving.Supply) (t : ℕ) (V : Cube a → Prop) :
    let q := bits t a
    let r := history t V
    let u := LapPrice.joint parent (Residue.fixed r)
    0<scale t a ∧ 4*(3*scale t a)≤q ∧
    u.run=r ∧ u.precise q ∧ u.first.price q=q*N t a ∧ u.second.price q=0 ∧
    u.charge q=q*N t a ∧
    Nat.card (Residue.shared q u.toBook)=2^(q*(N t a-excess t V)) ∧
    (∀ v : ArithmeticTransfer.Joint parent (scale t a), v.run=u.run → v.precise q →
      u.charge q ≤ v.charge q ∧ (v.charge q=u.charge q →
        Nat.card (Residue.shared q v.toBook) ≤ Nat.card (Residue.shared q u.toBook))) ∧
    (∀ b, IsLeast (Residue.costs parent r q b) (q*(N t a+(excess t V-b)))) ∧
    IsLeast {m | Pay (object t V) q m} (q*(N t a+excess t V)) := by
  obtain ⟨hn,l,hq⟩ := precision t a
  have step := Residue.joint_peak parent (s:=scale t a) (order t a) (pad V)
    (Finset.univ : Finset (Row t a)) hq
  have price' := (Residue.original parent (s:=scale t a) (order t a) (pad V)
    (Finset.univ : Finset (Row t a)) hq).2
  rw [used] at step price'
  exact ⟨hn,l,step.1,step.2.1,step.2.2.1,step.2.2.2.1,step.2.2.2.2.1,
    step.2.2.2.2.2.1,step.2.2.2.2.2.2,price',(price t V).2.2⟩

end
end VerifierLift.Aligned
