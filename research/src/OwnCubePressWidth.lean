import OwnCubePressNecessary

/-! With the two sampling rules and jumps (0,-I), the minimum
shared right-hand width is exactly two for the constructed moving
projection. The minimum shared left-hand width is M. The two
numerical widths do not use the same fixed factor. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Charges
open Bundle (Record Process)
open Port (Board)
variable {E j l d : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board E} (r : Record q A l B)
    {b : Slot E → Slot E} {X : ℕ → Square E}

def Right (X : ℕ → Square E) (d : ℕ) :=
  ∃ (U : ℕ → _root_.Matrix (Slot E) (Fin d) ℝ)
    (V : _root_.Matrix (Fin d) (Slot E) ℝ), ∀ t, U t*V=X t

def Left (X : ℕ → Square E) (d : ℕ) :=
  ∃ (U : _root_.Matrix (Slot E) (Fin d) ℝ)
    (V : ℕ → _root_.Matrix (Fin d) (Slot E) ℝ), ∀ t, U*V t=X t

theorem left_bound (full : jump r b X= -1) (same : Left X d) : 2^E≤d := by
  obtain ⟨U,V,law⟩ := same
  let T : _root_.Matrix (Fin d) (Slot E) ℝ :=
    Matrix.of fun i j => V (r.clock j+2) i (b j) - V (r.clock j+1) i (b j)
  have eq : U*T= -jump r b X := by
    ext i j
    simp only [jump,Matrix.of_apply,←law,Matrix.mul_apply,T,mul_sub,
      Finset.sum_sub_distrib,Matrix.neg_apply,neg_sub]
  have cap := Matrix.rank_mul_le_left U T
  rw [eq,full,neg_neg,Matrix.rank_one,Fintype.card_fin] at cap
  exact cap.trans (Matrix.rank_le_width _)

theorem right_bound (old : jump r id X=0) (full : jump r b X= -1) (same : Right X d) :
    2≤d := by
  obtain ⟨U,V,eq⟩ := same
  by_contra! small
  have bit (i : Slot E) : jump r b X i i= -1 := by rw [full];simp
  match d with
  | 0 =>
    have no := bit r.last
    simp only [jump,Matrix.of_apply,←eq,Matrix.mul_apply,Finset.univ_eq_empty,
      Finset.sum_empty,sub_self] at no
    norm_num at no
  | 1 =>
    have eval (col : Slot E → Slot E) (i : Slot E) :
        jump r col X i i=(U (r.clock i+1) i 0-U (r.clock i+2) i 0)*V 0 (col i) := by
      simp only [jump,Matrix.of_apply,←eq,Matrix.mul_apply,Fin.sum_univ_one,sub_mul]
    have vanishes (i : Slot E) : V 0 i=0 := by
      have a := eval id i
      have mark := bit i
      rw [old,id_eq,Matrix.zero_apply] at a
      rw [eval] at mark
      rcases mul_eq_zero.mp a.symm with zero|zero
      · rw [zero,zero_mul] at mark
        norm_num at mark
      exact zero
    have no := bit r.last
    rw [eval,vanishes,mul_zero] at no
    norm_num at no
  | _+2 => omega

theorem two_columns {h : Slot E} (ne : h≠r.last) :
    Right (reverse r h) 2 := by
  let U : ℕ → _root_.Matrix (Slot E) (Fin 2) ℝ := fun t =>
    Matrix.of fun i k => reverse r h t i (if k=0 then r.last else h)
  let V : _root_.Matrix (Fin 2) (Slot E) ℝ :=
    Matrix.of fun k j => if j=(if k=0 then r.last else h) then 1 else 0
  refine ⟨U,V,fun t => ?_⟩
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  by_cases a : j=r.last
  · subst j;simp [U,V,Ne.symm ne]
  by_cases c : j=h
  · subst j;simp [U,V,ne]
  have outside : reverse r h t i j=0 := by rw [other r a];simp [c]
  simp [U,V,a,c,outside]

theorem asymmetry {h : Slot E} (ne : h≠r.last)
    (gap : r.clock h+2≠r.clock r.last+1) :
    IsLeast {d : ℕ | Right (reverse r h) d} 2 ∧
    IsLeast {d : ℕ | Left (reverse r h) d} (2^E) := by
  have full := on_other r ne
  exact ⟨⟨two_columns r ne,fun _ witness => right_bound r (on_diagonal r gap) full witness⟩,
    ⟨⟨1,reverse r h,fun _ => one_mul _⟩,fun _ witness => left_bound r full witness⟩⟩
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.left_bound
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.right_bound
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.two_columns
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.asymmetry
