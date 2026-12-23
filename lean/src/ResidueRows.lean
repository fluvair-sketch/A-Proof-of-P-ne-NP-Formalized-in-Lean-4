import ResidueDegreeBound
import BoxAdvice

/-! One independent Boolean cell per pair (input,certificate),
|certificate| = 4|input|. All rows at the chosen length vary at
once. Older answers and any fixed additional interface are kept. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open BoxParity (Point line)
open Expo (widthSet)
variable {n : ℕ}
def R (n : ℕ) := 2^n
def S (n : ℕ) := 2^(4*n)
abbrev Data (n : ℕ) := Point (R n) (S n)
def numbering (n : ℕ) : Fin (R n) ≃ ↥(widthSet n) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,Expo.size];rfl)).symm
def word (n : ℕ) (i : Fin (R n)) := (numbering n i).val

theorem width (n : ℕ) (i : Fin (R n)) : (word n i).length=n :=
  Expo.mem.mp (numbering n i).property

def vary (B : BooleanOracle) (n : ℕ) (y : Data n) (v : W) :=
  if h : pairFst v∈widthSet n ∧ pairSnd v∈widthSet (4*n) then
    line y ((numbering n).symm ⟨_,h.1⟩) ((numbering (4*n)).symm ⟨_,h.2⟩)
  else B v

theorem basic (B : BooleanOracle) (n : ℕ) : good (vary B n) := by
  intro v
  by_cases h : pairFst v∈widthSet n ∧ pairSnd v∈widthSet (4*n)
  · simp only [vary,dite_eq_left h]
    exact fits.var _ _ le_rfl _
  simp only [vary,dite_eq_right h]
  exact fits.const _ _ _

theorem unaffected (B : BooleanOracle) (y : Data n) (p : z.length<n) :
    vary B n y z = B z := by
  have t := (pairFst_length_le z).trans_lt p
  rw [vary,dite_eq_right (fun h => t.ne (Expo.mem.mp h.1))]

theorem fixed (B : BooleanOracle) (n : ℕ) : frozen n (vary B n) := by
  intro z h a b
  rw [unaffected B a h,unaffected B b h]

theorem lookup (B : BooleanOracle) (y : Data n) (i : Fin (R n)) (j : Fin (S n)) :
    vary B n y (pair (word n i) (word (4*n) j))=line y i j := by
  have p := (numbering n i).property
  have q := (numbering (4*n) j).property
  simp only [vary,pairFst_pair,pairSnd_pair,word,dite_eq_left (And.intro p q)]
  simp
  exact congrArg (line y i) ((numbering (4*n)).symm_apply_apply j)

def openCell (A : BooleanOracle) (x v : W) := A (true::false::pair x v)
def count (A : BooleanOracle) (x : W) :=
  ((widthSet (4*x.length)).filter fun v => openCell A x v=true).card
def odd (A : BooleanOracle) (x : W) := decide (count A x%2=1)
def language (A : BooleanOracle) : Language := {x | odd A x=true}

theorem row_count (y : Data n) (i : Fin (R n)) :
    count (family U (vary B n) y) (word n i)=Fin.countP (line y i) := by
  rw [count,width,←counted_all (numbering (4*n))]
  apply congrArg Fin.countP
  funext j
  rw [openCell,family,(copies _ _ _).2]
  exact lookup _ _ _ _

theorem row_parity (y : Data n) (i : Fin (R n)) :
    odd (family U (vary B n) y) (word n i)=Schnorr.xorBool (S n) (line y i) := by
  rw [odd,row_count,parity]

end
end KnotRoundTrip.Next.Residue
