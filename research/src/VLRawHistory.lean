import VLRawFrame
import VLRawCost
import Mathlib.Data.Nat.Log

/-!
One completely specified pair of histories from local equations.
The number of passive ports is the least padding to 8^n after the
17 calibration positions. Neither pass, count nor a failed test
selector occurs in run, table or their dimensions.
-/
namespace VerifierLift.Raw
noncomputable section
open scoped Classical
open PNP Replay Residue
open Single (number pass count)
open Inventory (Place Row incidence liveRows)
variable {m d L : ℕ}

def entries (L : ℕ) := (2^(L+1)-1)^2
def request (m L : ℕ) := 17+2*(number m*(1+entries L))
def scale (m L : ℕ) := Nat.clog 8 (request m L)
def E (m L : ℕ) := 3*scale m L
def N (m L : ℕ) := 2^E m L
def Q (m L : ℕ) := 4*E m L+9
def pad (m L : ℕ) := N m L-2*(number m*(1+entries L))

abbrev Pair (m L : ℕ) := Place (Single.Raw m) (Row L)
abbrev Axis (m L : ℕ) := Site (Fin (pad m L)) (Single.Raw m) (Row L)

theorem count_rows (L : ℕ) : Fintype.card (Row L) = entries L := by
  unfold Inventory.Row
  rw [Fintype.card_coe,Inventory.domain,Finset.card_product,entries,pow_two]
  have a : (Inventory.words L).card=2^(L+1)-1 := by
    have h := Inventory.Census.all_card L
    omega
  rw [a]

theorem dimensions (m L : ℕ) :
    0<scale m L ∧ request m L≤N m L ∧
    N m L<8*request m L ∧ number m≤N m L ∧
    E m L+1≤Q m L ∧ Fintype.card (Axis m L)=N m L := by
  have start : 1<request m L := by unfold request;omega
  have pos : 0<scale m L := Nat.clog_pos (by decide) start
  have eq : N m L=8^scale m L := by rw [N,E,pow_mul];rfl
  have low : request m L≤N m L := by rw [eq];exact Nat.le_pow_clog (by decide) _
  have high : N m L<8*request m L := by
    have h : scale m L-1<Nat.clog 8 (request m L) := by
      unfold scale at *;omega
    have c := Nat.pow_lt_of_lt_clog h
    rw [eq,show scale m L=scale m L-1+1 by omega,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left c (by decide)
  refine ⟨pos,low,high,?_,by unfold Q;omega,?_⟩
  · have le : number m≤number m*(1+entries L) := Nat.le_mul_of_pos_right _ (by omega)
    unfold request at low;omega
  · unfold Axis Site Port
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_sum,Single.tables,Fintype.card_prod,Single.tables,count_rows]
    unfold pad
    unfold request at low
    rw [← show number m=m^(m^2+5) by rfl, Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_add,Nat.mul_one] at low
    omega

def bij (m L : ℕ) : Slot (E m L) ≃ Axis m L :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (dimensions m L).2.2.2.2.2.symm)

def table (m d L : ℕ) : Tensor (Axis m L) Pencil.Tri :=
  Pencil.encode (Fin (pad m L)) (incidence (Single.flag m d L))

def run (m d L : ℕ) : Run (E m L) where
  replay := ⟨1,fun _ => (table m d L Pencil.a).submatrix (bij m L) (bij m L)⟩
  fast := ⟨1,fun _ => (table m d L Pencil.c).submatrix (bij m L) (bij m L)⟩

theorem same (m d L : ℕ) :
    DefectBill.change (run m d L)=pack (bij m L) (incidence (Single.flag m d L)) := by
  have a : (run m d L).F=(table m d L Pencil.a).submatrix (bij m L) (bij m L) := by
    change (∑ _ : Fin 1,(table m d L Pencil.a).submatrix (bij m L) (bij m L))=_
    rw [Fin.sum_univ_one]
  have b : (run m d L).Zhat=(table m d L Pencil.c).submatrix (bij m L) (bij m L) := by
    change (∑ _ : Fin 1,(table m d L Pencil.c).submatrix (bij m L) (bij m L))=_
    rw [Fin.sum_univ_one]
  rw [DefectBill.change,a,b]
  ext i j
  exact congrArg (fun M : VerifierLift.Orbit.Sq (Axis m L) => M (bij m L i) (bij m L j))
    (Pencil.marks _).2.2

theorem extracted (m d L : ℕ) :
    ∃ F : Fraction.Frame (E m L) ↥(liveRows (Single.flag m d L)),
      DefectBill.change (run m d L)=F.total ∧ F.bounded := by
  obtain ⟨F,h,g⟩ := realize (bij m L) (Single.flag m d L)
  exact ⟨F,(same _ _ _).trans h.symm,g⟩

theorem sized (m d L : ℕ) :
    Fintype.card ↥(liveRows (Single.flag m d L))=count m d L := by
  rw [Fintype.card_coe,Single.count]
  congr 1
  ext p
  simp only [liveRows, Many.active, Finset.mem_filter]

theorem rank (m d L : ℕ) :
    IsLeast {r | Width (table m d L) r} (N m L+count m d L) ∧
    IsLeast {p | Pay (table m d L) (Q m L) p} (Q m L*(N m L+count m d L)) := by
  have h := Lattice.optimal (D:=Fin (pad m L)) (Inventory.dual (Single.flag m d L))
    (Inventory.supported _) (Inventory.tiny _) le_rfl
  rw [sized,(dimensions m L).2.2.2.2.2] at h
  refine ⟨h.2.1,h.2.2 _ ?_⟩
  rw [Lattice.Safe,mul_one]
  exact Loop.enough _

end
end VerifierLift.Raw
