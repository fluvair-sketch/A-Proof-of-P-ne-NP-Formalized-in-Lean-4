import OwnPortTree
import OwnPortSource

/-! Equality of two actual initial finite signatures is compatible
with different replies on the same continuation. Both the initial
words and their continuations have the same length. -/
namespace CoastlineQ.Own.Port.Board
open Complexity Complexity.CircuitCode
open PNP.Replay PNP.TriangleSimulation
open PNP.Weaving (Supply)
open Needle (Bits)
open scoped Classical
noncomputable section

variable {E n : ℕ} (b : Board E) (s : Supply)

def report (i : Slot E) (v : Bits) :=
  signature s.reader.level (pair b.commonCNF.encode ((b.codes i).encode++v))

def outcome (i : Slot E) (v : Bits) :=
  s.reader.answers b.commonCNF.encode ((b.codes i).encode++v)

theorem live (i : Slot E) : b.outcome s i []=true := by
  rw [outcome,List.append_nil]
  exact (s.correct _ _).mpr (b.initial i)

theorem index (i k : Slot E) : b.outcome s i (name k)=true ↔ i=k := by
  rw [outcome,s.correct,b.top i _ (name_size k).le,List.prefix_iff_eq_take,
    name_size k,List.take_of_length_le (name_size i).le,name_inj.eq_iff,eq_comm]

theorem read_row (i k : Slot E) : b.outcome s i (b.label k)=true ↔ i=k := by
  rw [outcome,s.correct,b.leaf,b.exactRow,b.distinct.eq_iff,eq_comm]

def replies : Square E := Matrix.of fun i k => if b.outcome s i (b.label k) then 1 else 0

theorem physical : b.replies s=b.failure := by
  rw [b.identity]
  ext i k
  simp only [replies,Matrix.of_apply,Matrix.one_apply,b.read_row s]

theorem distinguish (i k : Slot E) (ne : i≠k) :
    b.outcome s i (name i)=true ∧ b.outcome s k (name i)=false ∧
    b.report s i (name i)≠b.report s k (name i) := by
  have a := (b.index s i i).mpr rfl
  have c := Bool.eq_false_iff.mpr (mt (b.index s k i).mp (Ne.symm ne))
  refine ⟨a,c,fun e => ?_⟩
  have eq : b.outcome s i (name i)=b.outcome s k (name i) := congrArg s.reader.decode e
  exact Bool.false_ne_true (c.symm.trans (eq.symm.trans a))

theorem collide (s : Supply) :
    ∃ N, ∀ E≥N, ∀ b : Board E, ∃ i k : Slot E, i≠k ∧
      (b.codes i).encode.length=(b.codes k).encode.length ∧
      b.report s i []=b.report s k [] ∧
      b.outcome s i []=true ∧ b.outcome s k []=true ∧
      b.outcome s i (name i)=true ∧ b.outcome s k (name i)=false ∧
      b.report s i (name i)≠b.report s k (name i) := by
  obtain ⟨alphabet,finite⟩ := s.finite
  let K := alphabet.toFinset.card
  refine ⟨K,fun E large b => ?_⟩
  let f := fun i : Slot E => b.report s i []
  have sub : Finset.univ.image f⊆alphabet.toFinset := by
    intro w hit
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
    exact List.mem_toFinset.mpr (finite _ _)
  have no : ¬Function.Injective f := by
    intro inj
    have many := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at many
    exact Nat.not_le_of_lt (lt_of_le_of_lt large (show E<2^E from Nat.lt_two_pow_self)) many
  unfold Function.Injective at no
  push Not at no
  obtain ⟨i,k,eq,ne⟩ := no
  exact ⟨i,k,ne,(b.single i).1.trans (b.single k).1.symm,eq,b.live s i,b.live s k,
    b.distinguish s i k ne⟩

theorem read_kernel (b : Board (3*n)) (s : Supply) :
    b.replies s=PNP.KernelTensor.matrix s.middle n :=
  (b.physical s).trans (b.kernel s)

end
end CoastlineQ.Own.Port.Board
#print axioms CoastlineQ.Own.Port.Board.collide
#print axioms CoastlineQ.Own.Port.Board.read_kernel
