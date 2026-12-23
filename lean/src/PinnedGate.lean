import FixedHardness
import Complexitylib.SAT.Tseitin.Internal.Correctness
import Complexitylib.Classes.P.Range

/-! A fixed public panel can encode an arbitrary UNSAT test.
Only the branch with bit 6 clear reopens the SAT instance. A different
fixed panel works for both outcomes, on the identical original query. -/
namespace BarrierRoundTrip.Pinned
open Complexity Complexity.SAT
open Weave.OddCube (Corner origin)
open PanelFormula (candidate)
abbrev W := List Bool

def guardLit := Lit.pos 6
def translate (c : Clause) : Clause := guardLit :: c.mapVar (· + 8)
def units : CNF := [Lift.unitClause 0,Lift.unitClause 2,
  [Lit.negVar 4,Lit.negVar 4,Lit.negVar 4]]
def tail : Clause := [Lit.pos 0,Lit.negVar 0]
def inner (φ : CNF) : CNF := φ.map translate ++ [guardLit :: tail]
def gated (φ : CNF) : CNF := units ++ inner φ
def counter (φ : CNF) := (gated φ).encode.length+1
def exact3 (φ : CNF) := (CNF.to3Aux (counter φ) (gated φ)).1
def target (l : ℕ) := l/2 + 26
def index (l : ℕ) := 2^Nat.size (target l) - target l
def fill (l : ℕ) : CNF := [[Lit.pos 0,Lit.negVar 0,Lit.pos (index l)]]
def out (φ : CNF) := exact3 φ ++ fill (exact3 φ).encode.length
def root (φ : CNF) : LivePairs.Query := ((out φ).encode,[])
def easy : W := candidate origin
def switch : Corner := (false,false,true)
def alternate (x : Corner) : W :=
  [!x.1,false,!x.2.1,false,x.2.2,false,true,false]

theorem counter_ge (φ : CNF) : 8 ≤ counter φ := by
  rw [counter,gated,CNF.encode_append,List.length_append]
  exact le_trans (show 8 ≤ units.encode.length by decide) (by omega)

theorem fresh (φ : CNF) :
    ∀ c ∈ gated φ, ∀ l ∈ c, l.var < counter φ := by
  intro c h l mem
  exact Nat.lt_succ_of_le (((Clause.var_le_maxVar mem).trans
    (CNF.clause_maxVar_le_maxVar h)).trans (CNF.maxVar_le_encode_length _))

theorem shape (φ : CNF) : (out φ).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with h | h
  · exact CNF.to3Aux_is3CNF _ _ c h
  · rw [List.mem_singleton.mp h];rfl

theorem out_length (φ : CNF) :
    (out φ).encode.length = (exact3 φ).encode.length + (14 + 2*index (exact3 φ).encode.length) := by
  rw [out,CNF.encode_append,List.length_append]
  simp only [fill,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar]
  omega

theorem length_power (φ : CNF) :
    (out φ).encode.length + 38 = 2^(Nat.size (target (exact3 φ).encode.length) + 1) := by
  rw [out_length,pow_succ]
  have even := Lift.encode_even (exact3 φ)
  have room := Nat.lt_size_self (target (exact3 φ).encode.length)
  have calcT : 2 * target (exact3 φ).encode.length = (exact3 φ).encode.length + 52 :=
    by unfold target;omega
  unfold index
  omega

theorem easy_length : easy.length = 8 := rfl

theorem fill_eval (α : TotalAssignment) (l : ℕ) : CNF.evalTotal α (fill l) = true := by
  simp only [fill,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
    List.any_nil,Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal]
  cases α 0 <;> rfl

theorem eval_append (α : TotalAssignment) (a b : CNF) :
    CNF.evalTotal α (a ++ b) = (CNF.evalTotal α a && CNF.evalTotal α b) :=
  List.all_append

theorem out_eval (φ : CNF) (α : TotalAssignment) :
    CNF.evalTotal α (out φ) = CNF.evalTotal α (exact3 φ) := by
  rw [out,eval_append,fill_eval,Bool.and_true]

end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.shape
#print axioms BarrierRoundTrip.Pinned.length_power
#print axioms BarrierRoundTrip.Pinned.out_eval
