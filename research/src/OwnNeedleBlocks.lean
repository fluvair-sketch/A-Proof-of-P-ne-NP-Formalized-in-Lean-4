import OwnWire

/-! A movable unary separator. Breaking the first wire number
into two changes the parsing of the next gate, then the gate
boundaries synchronize again. The ordinary block contains three
gates and the selected block four. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.CircuitCode
noncomputable section

def off (s : ℕ) : RawGate := ⟨.or,2*s,2*s,false,false⟩

def plain (s : ℕ) : RawCircuit :=
  [⟨.and,2*s,s+3,false,false⟩,off s,off s]

def picked (s i : ℕ) : RawCircuit :=
  [⟨.and,i,2*s-1-i,false,false⟩,⟨.and,s,0,true,true⟩,
    ⟨.or,2*s-1,2*s,false,true⟩,off s]

def pile (s d : ℕ) : RawCircuit := (List.replicate d (plain s)).flatten

def blocks (s d j i : ℕ) : RawCircuit :=
  pile s j ++ picked s i ++ pile s (d-j-1)

def loc (s j i : ℕ) := (11*s+18)*j+3+i

theorem pile_length (s d : ℕ) : (pile s d).length=3*d := by
  induction d with
  | zero => simp [pile]
  | succ d ih =>
    rw [pile,List.replicate_succ,List.flatten_cons,List.length_append]
    change 3+(pile s d).length=_
    rw [ih];omega

theorem block_length (s d j i : ℕ) (h : j<d) :
    (blocks s d j i).length=3*d+1 := by
  simp only [blocks,List.length_append,pile_length,picked,List.length_cons,List.length_nil]
  omega

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.block_length
