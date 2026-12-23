import OwnPortFillClauseScan

/-! Recognize the data clauses without mistaking the tautology for
one of them. The evaluation theorem holds for arbitrary assignments,
including assignments shorter than the declared label region. -/
namespace CoastlineQ.Own.Port.Fill
open Complexity Complexity.SAT
open PNP.Replay (Slot)
open Needle (Bits)
open scoped Classical
noncomputable section

variable {E : ℕ} (b : Board E) (label : Slot E → Bits) (L : ℕ)

private def safe (n : ℕ) : Clause := [⟨true,n⟩,⟨false,n⟩,⟨true,n⟩]

private theorem layout :
    b.boardFormula label L = safe (b.base.length+L) ::
      (Finset.univ : Finset (Slot E × Fin L)).toList.map
        (fun z => pin (b.site z.1) (b.base.length+z.2.val) (Assignment.get (label z.1) z.2.val)) :=
  rfl

private theorem distinct (i j n : ℕ) (v : Bool) : pin i j v ≠ safe n := by
  cases v <;> simp [pin,safe]

private theorem pin_eq (i j k l : ℕ) (v u : Bool) :
    pin i j v = pin k l u ↔ i = k ∧ j = l ∧ v = u := by
  simp [pin]
  tauto

theorem member (i j : ℕ) (v : Bool) :
    pin i j v ∈ b.boardFormula label L ↔
      ∃ (k : Slot E) (a : Fin L), i = b.site k ∧ j = b.base.length+a.val ∧
        v = Assignment.get (label k) a.val := by
  rw [layout,List.mem_cons,or_iff_right (distinct i j _ v)]
  constructor
  · intro mem
    obtain ⟨⟨k,a⟩,_,eq⟩ := List.mem_map.mp mem
    exact ⟨k,a,(pin_eq _ _ _ _ _ _).mp eq.symm⟩
  rintro ⟨k,a,eq⟩
  exact List.mem_map.mpr ⟨(k,a),by simp,((pin_eq _ _ _ _ _ _).mpr eq).symm⟩

private theorem satisfied (w : Assignment) (n : ℕ) : Clause.eval w (safe n) = true := by
  cases h : Assignment.get w n <;> simp [safe,Clause.eval,Lit.eval,h]

private theorem read (w : Assignment) (i j : ℕ) (v : Bool) :
    Clause.eval w (pin i j v) = true ↔ Assignment.get w i = true ∨ Assignment.get w j = v := by
  simp [pin,Clause.eval,Lit.eval]

theorem semantics (w : Assignment) :
    CNF.eval w (b.boardFormula label L) = true ↔
      ∀ (k : Slot E) (a : Fin L), Assignment.get w (b.site k) = true ∨
        Assignment.get w (b.base.length+a.val) = Assignment.get (label k) a.val := by
  rw [layout,CNF.eval_cons,satisfied,Bool.true_and,CNF.eval,List.all_eq_true]
  constructor
  · intro all k a
    exact (read _ _ _ _).mp (all _ (List.mem_map.mpr ⟨(k,a),by simp,rfl⟩))
  intro check c mem
  obtain ⟨⟨k,a⟩,_,rfl⟩ := List.mem_map.mp mem
  exact (read _ _ _ _).mpr (check k a)

theorem room : b.base.length+L ≤ (b.boardFormula label L).encode.length := by
  apply le_trans _ (CNF.maxVar_le_encode_length _)
  rw [layout,CNF.maxVar_cons]
  exact (le_max_left _ _).trans (le_max_left _ _)

end
end CoastlineQ.Own.Port.Fill
#print axioms CoastlineQ.Own.Port.Fill.member
#print axioms CoastlineQ.Own.Port.Fill.semantics
#print axioms CoastlineQ.Own.Port.Fill.room
