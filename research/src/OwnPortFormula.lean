import OwnPortBoard
import PNP.PrefixLanguage
import Complexitylib.SAT.ThreeSAT

/-! All codes of the board use one CNF. A false site activates
the clauses for its label. The single tautology gives the concrete
unary encoding enough space for a full witness, even at label width zero. -/
namespace CoastlineQ.Own.Port.Board
open Complexity Complexity.SAT
open KnotRoundTrip.Next
open PNP.Replay (Slot)
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section

variable {E : ℕ} (b : Board E) (label : Slot E → List Bool) (L : ℕ)

private def room (n : ℕ) : Clause := [⟨true,n⟩,⟨false,n⟩,⟨true,n⟩]

private def insist (i : Slot E) (k : ℕ) : Clause :=
  let l : Lit := ⟨Assignment.get (label i) k,b.base.length+k⟩
  [⟨true,b.site i⟩,l,l]

def boardFormula : CNF :=
  room (b.base.length+L) ::
    (Finset.univ : Finset (Slot E × Fin L)).toList.map (fun p => b.insist label p.1 p.2.val)

theorem boardSyntax : (b.boardFormula label L).Is3CNF := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl|other
  · rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp other
  rfl

theorem boardSize : (b.boardFormula label L).length = 2^E*L+1 := by
  simp only [boardFormula,List.length_cons,List.length_map,Finset.length_toList,
    Finset.card_univ,Fintype.card_prod,Slot,Fintype.card_fin]

private theorem room_true (n : ℕ) (w : Assignment) : Clause.eval w (room n) = true := by
  cases h : Assignment.get w n <;> simp [room,Clause.eval,Lit.eval,h]

private theorem active_site (i a : Slot E) (u : List Bool) :
    Assignment.get ((b.codes i).encode ++ u) (b.site a) = true ↔ i ≠ a := by
  have bound := (List.getElem?_eq_some_iff.mp (b.single a).2.2.1).choose
  have inside : b.site a < (b.codes i).encode.length := bound.trans_eq (b.single i).1.symm
  rw [Assignment.get,List.getElem?_append_left inside]
  by_cases eq : i = a
  · subst a
    simp [(b.single i).2.1]
  have diff : b.site a ≠ b.site i := fun h => eq (b.sites h.symm)
  rw [(b.single i).2.2.2 _ diff,(b.single a).2.2.1]
  exact iff_of_true rfl eq

private theorem read_label (i : Slot E) (u : List Bool) (k : ℕ) :
    Assignment.get ((b.codes i).encode ++ u) (b.base.length+k) = Assignment.get u k := by
  rw [Assignment.get,Assignment.get,← (b.single i).1,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

private theorem clause (i a : Slot E) (u : List Bool) (k : ℕ) :
    Clause.eval ((b.codes i).encode ++ u) (b.insist label a k) = true ↔
      i ≠ a ∨ Assignment.get u k = Assignment.get (label a) k := by
  simp [insist,Clause.eval,Lit.eval,read_label,active_site]

/-- On a board code the formula tests exactly the L subsequent bits
using the library's default-false convention for short assignments. -/
theorem boardEval (i : Slot E) (u : List Bool) :
    CNF.eval ((b.codes i).encode ++ u) (b.boardFormula label L) = true ↔
      ∀ k < L, Assignment.get u k = Assignment.get (label i) k := by
  rw [boardFormula,CNF.eval_cons,room_true,Bool.true_and,CNF.eval,List.all_eq_true]
  constructor
  · intro all k lt
    have one := all (b.insist label i k) (List.mem_map.mpr
      ⟨(i,⟨k,lt⟩),by simp,rfl⟩)
    exact ((b.clause label i i u k).mp one).resolve_left (not_not.mpr rfl)
  intro agree c mem
  obtain ⟨⟨a,k⟩,_,rfl⟩ := List.mem_map.mp mem
  apply (b.clause label i a u k.val).mpr
  by_cases eq : i = a
  · subst a
    exact Or.inr (agree _ k.isLt)
  exact Or.inl eq

theorem boardWitness (same : ∀ i, (label i).length = L) (i : Slot E) :
    ThreeSAT.Witness (b.boardFormula label L).encode ((b.codes i).encode ++ label i) := by
  have bound : b.base.length+L ≤ (b.boardFormula label L).maxVar := by
    rw [boardFormula,CNF.maxVar_cons]
    exact (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨⟨_,rfl,?_,(b.boardEval label L i (label i)).mpr (fun _ _ => rfl)⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (b.boardSyntax label L)⟩
  rw [List.length_append,(b.single i).1,same]
  exact (bound.trans (CNF.maxVar_le_encode_length _)).trans (Nat.le_succ _)

theorem boardTree (same : ∀ i, (label i).length = L) (i : Slot E) (v : List Bool)
    (short : v.length ≤ L) :
    Live (b.boardFormula label L).encode ((b.codes i).encode ++ v) ↔ v <+: label i := by
  constructor
  · rintro ⟨w,⟨⟨φ,encoded,_,model⟩,_⟩,rest,whole⟩
    have eq := CNF.encode_injective encoded
    subst φ
    subst w
    rw [List.append_assoc] at model
    have read := (b.boardEval label L i (v++rest)).mp model
    have le := short.trans_eq (same i).symm
    apply List.prefix_iff_getElem.mpr
    refine ⟨le,fun k hk => ?_⟩
    have bit := read k (hk.trans_le short)
    rw [Assignment.get,Assignment.get,List.getElem?_append_left hk,
      List.getElem?_eq_getElem hk,List.getElem?_eq_getElem (hk.trans_le le)] at bit
    exact bit
  rintro ⟨rest,e⟩
  exact ⟨_,b.boardWitness label L same i,rest,by rw [List.append_assoc,e]⟩

def formula : CNF := b.boardFormula b.row (Shore.width b.page)

theorem «syntax» : b.formula.Is3CNF := b.boardSyntax _ _

theorem clauses : b.formula.length = 2^E * Shore.width b.page + 1 := b.boardSize _ _

theorem tree (i : Slot E) (v : List Bool) (small : v.length ≤ (b.row i).length) :
    Live b.formula.encode ((b.codes i).encode ++ v) ↔ v <+: b.row i :=
  b.boardTree b.row (Shore.width b.page) b.width i v (small.trans_eq (b.width i))

end
end CoastlineQ.Own.Port.Board
#print axioms CoastlineQ.Own.Port.Board.boardSyntax
#print axioms CoastlineQ.Own.Port.Board.boardSize
#print axioms CoastlineQ.Own.Port.Board.boardWitness
#print axioms CoastlineQ.Own.Port.Board.boardTree
#print axioms CoastlineQ.Own.Port.Board.syntax
#print axioms CoastlineQ.Own.Port.Board.clauses
#print axioms CoastlineQ.Own.Port.Board.tree
