import PanelFormula
import Complexitylib.SAT.ThreeSAT.Completeness
import Complexitylib.Classes.P.Unary

/-! Keep the original formula verbatim. Three fresh forced bits are
placed after all original variables. A tautological final clause sets
the radius of the joint public wire without a witness-dependent choice. -/
namespace BarrierRoundTrip.Lift
open Complexity Complexity.SAT

abbrev W := List Bool
def offset (l : ℕ) := 2*l+2
def target (l : ℕ) := 45*(l/2)+93
def padIndex (l : ℕ) := 2^(Nat.size (target l)) - target l

def unitClause (j : ℕ) : Clause := [⟨true,j⟩,⟨true,j⟩,⟨true,j⟩]
def extra (l : ℕ) : CNF :=
  [unitClause (offset l),unitClause (offset l + 2),unitClause (offset l + 6),
    [⟨true,0⟩,⟨false,0⟩,⟨true,padIndex l⟩]]

def padded (φ : CNF) : CNF := φ ++ extra φ.encode.length
def appendCode (x : W) : W := x ++ (extra x.length).encode
def packedCode (x : W) := Complexity.pair (appendCode x) []

theorem encode_padded (φ : CNF) : (padded φ).encode = appendCode φ.encode :=
  CNF.encode_append _ _
end BarrierRoundTrip.Lift
