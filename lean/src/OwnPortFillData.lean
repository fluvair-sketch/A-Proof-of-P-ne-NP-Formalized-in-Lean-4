import OwnPortTree

/-! A uniform completion rule on the concrete encoded formula
and the proposed partial assignment. Default to true, except when a
present negative output clause has an already false first literal. -/
namespace CoastlineQ.Own.Port.Fill
open Complexity Complexity.SAT
open Needle (Bits)
open scoped Classical
noncomputable section

def pin (i j : ℕ) (v : Bool) : Clause := [⟨true,i⟩,⟨v,j⟩,⟨v,j⟩]
def encoded (i j : ℕ) := CNF.encode [pin i j false]

def occurs (z : Bits) (i j : ℕ) :=
  ∃ k<z.length+1, z.take k∈ThreeSAT.Syntax.language ∧
    (z.drop k).take (encoded i j).length=encoded i j ∧
    (z.drop k).drop (encoded i j).length∈ThreeSAT.Syntax.language

def blocked (z u : Bits) (j : ℕ) :=
  ∃ i<u.length, u[i]?.getD false=false ∧ occurs z i j

def fill (z u : Bits) :=
  u ++ (List.range (z.length+1-u.length)).map (fun i => decide (¬blocked z u (u.length+i)))

def complete (x : Bits) := fill (pairFst x) (pairSnd x)
def decision (x : Bits) := ThreeSAT.Witness (pairFst x) (complete x)

end
end CoastlineQ.Own.Port.Fill
