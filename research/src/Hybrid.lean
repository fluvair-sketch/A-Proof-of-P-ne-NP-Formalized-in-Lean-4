import SharpCost
import AffineRestriction

/-!
Give the circuit both the public bits (terminated by a one) and all
candidate verdicts. The same lower bound still holds since BOTH inputs
vary affinely on the equal-length family. This is a nonuniform circuit
bound with all affine operations free, not a bit-time estimate.
-/
namespace VerifierLift.Hybrid
noncomputable section
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Registers VerifierLift.Tables
open Parity (F Aff Computes Wire)
open scoped Classical
variable {m L q k : ℕ}

abbrev Raw (L : ℕ) := Fin (L+1) → F
def bit (w : Word) (i : ℕ) : F := if Assignment.get w i then 1 else 0
def tape (L : ℕ) (w : Word) : Raw L := fun i =>
  if i.val = w.length then 1 else bit w i.val
def jointInput (L : ℕ) (w : Word) := (tab L w,tape L w)

section
variable {V : Type} [AddCommGroup V]

def Packed (f : V → Word) := ∀ i, Aff (fun v => bit (f v) i)
theorem fixed (w : Word) : Packed (fun _ : V => w) := by
  intro i x y
  exact (add_sub_cancel_right _ _).symm

theorem join {f g : V → Word} (hf : Packed f) (hg : Packed g)
    (len : ∀ v, (f v).length = (f 0).length) :
    Packed fun v => f v ++ g v := by
  intro i
  by_cases lt : i < (f 0).length
  · have eq (v) : bit (f v ++ g v) i = bit (f v) i := by
      unfold bit Assignment.get
      rw [List.getElem?_append_left (by rw [len];exact lt)]
    simp only [eq]
    exact hf i
  · have eq (v) : bit (f v ++ g v) i = bit (g v) (i - (f 0).length) := by
      unfold bit Assignment.get
      rw [List.getElem?_append_right (by rw [len];omega),len v]
    simp only [eq]
    exact hg _

theorem to_tape {f : V → Word} (hf : Packed f)
    (len : ∀ v, (f v).length = (f 0).length) (L : ℕ) :
    Aff fun v => tape L (f v) := by
  intro x y
  funext i
  simp only [tape,Pi.add_apply,Pi.sub_apply,len]
  by_cases e : i.val = (f 0).length
  · simp [e]
  · simp only [ite_eq_right e]
    exact hf _ _ _

end

theorem one_bit {I : Type} (i : I) (g : F → F) : Aff (fun v : I → F => g (v i)) := by
  have e (a : F) : g a = g 0 + (g 1 - g 0)*a := by
    rcases (by decide : ∀ t : F, t=0 ∨ t=1) a with rfl|rfl <;> simp
  intro v u
  change g (v i+u i) = g (v i) + g (u i) - g 0
  rw [e (v i+u i),e (v i),e (u i)]
  ring

theorem data_fields (l : List (Addr m)) :
    Packed (fun v : Bits m => CNF.encode (l.flatMap fun a => pairC a (v a))) := by
  induction l with
  | nil => exact fixed _
  | cons a l ih =>
    simp only [List.flatMap_cons,CNF.encode_append]
    refine join ?_ ih ?_
    · exact fun i => one_bit a (fun z => bit (pairC a z).encode i)
    · exact fun v => same_pair a (v a)

theorem public_affine (m L : ℕ) : Aff (fun v : Bits m => tape L (encoded v)) := by
  refine to_tape (f:=fun v : Bits m => encoded v) ?_ same_length L
  have eq : (fun v : Bits m => encoded v) =
      (fun v => (base m).encode ++ CNF.encode ((addresses m).flatMap (fun a => pairC a (v a)))) :=
    funext (fun v => CNF.encode_append _ _)
  rw [eq]
  exact join (fixed _) (data_fields _) (fun _ => rfl)

theorem joint_affine (m L : ℕ) : Aff (fun v : Bits m => jointInput L (encoded v)) := by
  intro u v
  apply Prod.ext
  · simp only [jointInput,Prod.fst_sub,Prod.fst_add,← table,map_add,map_zero,sub_zero]
  · exact public_affine m L u v

def Charge (L q k : ℕ) := ∃ f : Wire (Table L × Raw L), Computes k f ∧
    ∀ x : Word, x.length ≤ L → (f (jointInput L x) ≠ 0 ↔ x ∈ Source.expensive q)

def TapeCharge (L q k : ℕ) := ∃ f : Wire (Raw L), Computes k f ∧
    ∀ x : Word, x.length ≤ L → (f (tape L x) ≠ 0 ↔ x ∈ Source.expensive q)

theorem from_tape (h : TapeCharge L q k) : Charge L q k := by
  obtain ⟨f,comp,ok⟩ := h
  have p : Aff (fun z : Table L × Raw L => z.2) := by
    intro x y
    simp
  exact ⟨_,comp.pull p,ok⟩

theorem upper (hq : 15 ≤ q) (hm : 0 < m) (bound : L ≤ m^4) :
    Charge L q (8*m^3) := by
  obtain ⟨f,comp,ok⟩ := Tables.readout hm bound
  have p : Aff (fun z : Table L × Raw L => z.1) := by
    intro x y
    simp
  exact ⟨_,comp.pull p,fun x len => ok x len q hq⟩

theorem lower (hq : 15 ≤ q) (hm : 0 < m) (bound : 1024*m^4 ≤ L) (h : Charge L q k) :
    m^3 ≤ k+1 := by
  obtain ⟨f,comp,ok⟩ := h
  rw [← addr_count]
  apply Parity.cube (joint_affine m L) comp
  intro v
  have len := (lengths hm v).trans bound
  have e := (ok (encoded v) len).trans (decode_cost len hq).symm
  have inj := (independent_cube hm bound).1
  rw [← table] at e
  have equ : embed m L v = 0 ↔ v = 0 :=
    ⟨fun hz => inj (hz.trans (map_zero _).symm),fun hz => by rw [hz,map_zero]⟩
  exact not_iff_not.mp (e.trans (not_congr equ))

theorem matched (hq : 15 ≤ q) (hm : 0 < m) :
    Charge (1024*m^4) q (1728*m^3) ∧
    ∀ k, Charge (1024*m^4) q k → m^3 ≤ k+1 := by
  have b : 1024*m^4 ≤ (6*m)^4 := by rw [mul_pow];exact Nat.mul_le_mul_right _ (by decide)
  have up := upper hq (by omega : 0 < 6*m) b
  rw [show 8*(6*m)^3 = 1728*m^3 by ring] at up
  exact ⟨up,fun _ h => lower hq hm le_rfl h⟩

end
end VerifierLift.Hybrid
