import VLInventoryEndpoint

/-!
A common power-of-two dimension works for both inventories, all levels
and both original bills. The price gap of the tensors is exactly the
base-two logarithm of the ratio of the two largest retention sets.
The unrestricted totals themselves are identical.
-/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open PNP Replay
open Source (Word)
variable {k L : ℕ}

def scale (L : ℕ) := 4*L+6
def degree (L : ℕ) := 3*scale L
def total (L : ℕ) := 2^degree L
def height (L : ℕ) := 4*degree L+9
abbrev Index (L : ℕ) := Place (Row L) (Col L)
def extra (L : ℕ) := total L - 2*Fintype.card (Index L)
abbrev Axis (L : ℕ) := Port (Fin (extra L)) (Index L)
abbrev Relation (L : ℕ) := Row L → Col L → Prop

theorem room (L : ℕ) : 2*Fintype.card (Index L)≤total L := by
  have a : Fintype.card (Row L)≤2^(4*L+4) := by
    unfold Row
    rw [Fintype.card_coe,domain,Finset.card_product]
    have e := Nat.mul_le_mul (words_bound L) (words_bound L)
    rwa [← pow_add,show 2*L+2+(2*L+2)=4*L+4 by omega] at e
  have b : Fintype.card (Col L)≤2^(6*L+8) := by
    unfold Col
    rw [Fintype.card_prod,Fintype.card_coe (words (L+1))]
    have e := Nat.mul_le_mul a (words_bound (L+1))
    rwa [← pow_add,show 4*L+4+(2*(L+1)+2)=6*L+8 by omega] at e
  have c : Fintype.card (Row L)*Fintype.card (Col L) ≤ 2^(10*L+12) := by
    have e := Nat.mul_le_mul a b
    rwa [← pow_add,show 4*L+4+(6*L+8)=10*L+12 by omega] at e
  have d := a.trans (Nat.pow_le_pow_right (by decide)
    (show 4*L+4≤10*L+12 by omega))
  have sum : Fintype.card (Index L)≤2^(10*L+12)*2 := by
    change Fintype.card (Row L ⊕ Row L × Col L)≤_
    rw [Fintype.card_sum,Fintype.card_prod, Nat.mul_two]
    exact Nat.add_le_add d c
  apply (Nat.mul_le_mul_left 2 sum).trans
  rw [← pow_succ,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold degree scale;omega)

theorem capacity (L : ℕ) : Fintype.card (Axis L)=total L := by
  unfold Axis Port extra
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Nat.mul_comm (Fintype.card (Index L)),Nat.sub_add_cancel (room L)]

def order (L : ℕ) : Slot (degree L) ≃ Axis L :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (capacity L).symm)

def object (V : Relation L) := Pencil.encode (Fin (extra L)) (incidence V)
def schedule (V : Relation L) : Run (degree L) where
  replay := ⟨1,fun _ => (object V Pencil.a).submatrix (order L) (order L)⟩
  fast := ⟨1,fun _ => (object V Pencil.c).submatrix (order L) (order L)⟩

theorem difference (V : Relation L) :
    DefectBill.change (schedule V)=Residue.pack (order L) (incidence V) := by
  have a : (schedule V).F=(object V Pencil.a).submatrix (order L) (order L) := by
    change (∑ _ : Fin 1, (object V Pencil.a).submatrix (order L) (order L))=_
    rw [Fin.sum_univ_one]
  have c : (schedule V).Zhat=(object V Pencil.c).submatrix (order L) (order L) := by
    change (∑ _ : Fin 1, (object V Pencil.c).submatrix (order L) (order L))=_
    rw [Fin.sum_univ_one]
  rw [DefectBill.change,a,c]
  ext i j
  exact congrArg (fun B : VerifierLift.Orbit.Sq (Axis L) => B (order L i) (order L j))
    (Pencil.marks _).2.2

theorem range_ok (L : ℕ) : degree L+1≤height L := by unfold height;omega

theorem optimum (V : Relation L) :
    IsLeast {r | Width (object V) r} (total L+(liveRows V).card) ∧
    IsLeast {r | Pay (object V) (height L) r} (height L*(total L+(liveRows V).card)) := by
  have sz : Fintype.card (Port (Fin (extra L)) (Place (Row L) (Col L)))=total L := capacity _
  have h := Lattice.optimal (D:=Fin (extra L)) (dual V) (supported V) (tiny V) le_rfl
  rw [Fintype.card_coe,sz] at h
  refine ⟨h.2.1,h.2.2 _ ?_⟩
  rw [Lattice.Safe,mul_one]
  exact Loop.enough _

def number (V : Relation L) :=
  Nat.card (Residue.shared (height L) (Residue.fixed (schedule V)))

theorem peak (V : Relation L) :
    (Residue.fixed (schedule V)).total (height L)=height L*total L ∧
    number V = 2^(height L*(total L-(liveRows V).card)) ∧
    Residue.both (schedule V) (height L) (liveRows V).card := by
  have cap := (exact_counts V).1
  have eq : (incidence V).rank=Fintype.card ↥(liveRows V) := cap.trans (Fintype.card_coe _).symm
  obtain ⟨u,_,_,_,_,_,g⟩ := Residue.packed (schedule V) (order L) (incidence V)
    (difference V) (tiny V) (dual V) eq
  have p := ((g (height L)).2.2.2.2 (range_ok L)).2
  rw [cap] at p
  have f := (Residue.fixed_spec (schedule V)).2.2.2.2.2 (height L)
  have le := p.2 ⟨Residue.fixed _,rfl,f.1,f.2.2.2.1,rfl⟩
  have e := difference V
  have c : Residue.Clear 0 (DefectBill.change (schedule V)) := by
    rw [e];exact Residue.clear_pack _ (tiny V)
  have r : (DefectBill.change (schedule V)).rank=(liveRows V).card := by
    rw [e,(Residue.square _ _).2,cap]
  have ge : Residue.Retains (Residue.fixed (schedule V)) (height L) (liveRows V).card :=
    Residue.cancelling _ c (add_zero _) (add_zero _) r.le _
  exact ⟨f.2.2.2.1,le_antisymm le ge,p⟩

end
end VerifierLift.Inventory
