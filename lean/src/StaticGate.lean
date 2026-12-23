import PinnedCodec
import FreeTape

/-! One exact three-literal formula, fixed BEFORE the address a is
chosen. The legal eight prefixes are now (corner pattern ++ a). -/
namespace BarrierRoundTrip.Static
open Complexity Complexity.SAT
open Pinned (exact3 gated counter guardLit units inner translate)
open Weave.OddCube (Corner origin)
open PanelFormula (candidate)
open TapeCuts (fits possible)
abbrev W := List Bool

def target (l m : ℕ) := l/2 + 26 + 2*m
def pad (l m : ℕ) := 2^(Nat.size (target l m) + 1) - target l m
def finish (m l : ℕ) : CNF := [[Lit.pos 0,Lit.negVar 0,Lit.pos (pad l m)]]
def formula (φ : CNF) (m : ℕ) := exact3 φ ++ finish m (exact3 φ).encode.length
def root (φ : CNF) (m : ℕ) : LivePairs.Query := ((formula φ m).encode,[])

theorem three (φ : CNF) (m : ℕ) : (formula φ m).Is3CNF := by
  intro c mem
  rcases List.mem_append.mp mem with old|last
  · exact CNF.to3Aux_is3CNF _ _ c old
  · rw [List.mem_singleton.mp last];rfl

theorem formula_length (φ : CNF) (m : ℕ) :
    (formula φ m).encode.length = (exact3 φ).encode.length +
      (14 + 2*pad (exact3 φ).encode.length m) := by
  rw [formula,CNF.encode_append,List.length_append]
  simp only [finish,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar]
  omega

theorem long (φ : CNF) (m : ℕ) : 8+m ≤ (formula φ m).encode.length+1 := by
  rw [formula_length]
  have low : 2*m ≤ target (exact3 φ).encode.length m := by unfold target;omega
  have t := Nat.lt_size_self (target (exact3 φ).encode.length m)
  unfold pad
  rw [Nat.pow_succ]
  omega

theorem power (φ : CNF) (m : ℕ) :
    (formula φ m).encode.length + 38 + 4*m =
      2^(Nat.size (target (exact3 φ).encode.length m) + 2) := by
  rw [formula_length,Nat.pow_add 2 _ 2,show (2:ℕ)^2=4 by rfl]
  have even := Lift.encode_even (exact3 φ)
  have room := Nat.lt_size_self (target (exact3 φ).encode.length m)
  have calcT : 2 * target (exact3 φ).encode.length m = (exact3 φ).encode.length + 52 + 4*m :=
    by unfold target;omega
  unfold pad
  rw [Nat.pow_succ]
  omega

private theorem clause_long (c : Clause) :
    c.encode.length ≤ (c.mapVar (·+8)).encode.length := by
  induction c with
  | nil => exact le_rfl
  | cons l c ih =>
    change _ ≤ (Clause.encode (l.mapVar (·+8) :: Clause.mapVar (·+8) c)).length
    rw [Clause.encode_cons',Clause.encode_cons']
    simp only [List.length_append,List.length_replicate,Lit.mapVar] at *
    omega

theorem counter_room (φ : CNF) : 8 + φ.encode.length ≤ counter φ := by
  have len : φ.encode.length ≤ (inner φ).encode.length := by
    induction φ with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      change _ ≤ (CNF.encode (translate c :: inner cs)).length
      rw [CNF.encode_cons,CNF.encode_cons,translate,Clause.encode_cons']
      simp only [List.length_append]
      have enough := clause_long c
      omega
  rw [counter,gated,CNF.encode_append,List.length_append]
  have head : 8 ≤ units.encode.length := by decide
  omega

theorem eval (φ : CNF) (m : ℕ) (α : TotalAssignment) :
    CNF.evalTotal α (formula φ m) = CNF.evalTotal α (exact3 φ) := by
  have taut : CNF.evalTotal α (finish m (exact3 φ).encode.length) = true := by
    simp only [finish,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
      List.any_nil,Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal]
    cases α 0 <;> rfl
  rw [formula,Pinned.eval_append,taut,Bool.and_true]

end BarrierRoundTrip.Static
#print axioms BarrierRoundTrip.Static.power
#print axioms BarrierRoundTrip.Static.long
#print axioms BarrierRoundTrip.Static.counter_room
