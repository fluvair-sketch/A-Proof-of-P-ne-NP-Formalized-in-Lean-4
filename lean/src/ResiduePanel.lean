import ResidueAdvice

/-! The 390-bit measured panel is one member of this family. A whole
row key x can be read back in FP on the literal P panel by taking
the third literal's sign in each printed fourteen-bit clause. It
is a public task field, not the original hidden 3-CNF. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open Complexity.SAT
open Spot.Free (board code)
open Spot (data)

def fragment (b : Bool) := CNF.encode [Spot.Free.row b]
def chunks (x : W) := x.flatMap fragment
def widthAt (z : W) := ((data z).length-14)/14
def place (i : ℕ) := 22+14*i
def decode (z : W) := (List.range (widthAt z)).map fun i => Assignment.get (data z) (place i)

theorem part (b : Bool) :
    (fragment b).length=14 ∧ Assignment.get (fragment b) 8=b := by cases b <;> exact ⟨rfl,rfl⟩

theorem current (x : W) (i : ℕ) (t : i<x.length) :
    Assignment.get (chunks x) (8+14*i)=x[i] := by
  induction x generalizing i with
  | nil => contradiction
  | cons b x ih =>
    have l : chunks (b::x)=fragment b++chunks x := rfl
    rw [l]
    cases i
    · rw [Assignment.get_append_left _ _ _ (by rw [(part b).1];decide)]
      exact (part b).2
    next i =>
      rw [Assignment.get,List.getElem?_append_right (by rw [(part b).1];omega),
        (part b).1,show 8+14*(i+1)-14=8+14*i from by omega]
      exact ih i (Nat.lt_of_succ_lt_succ t)

theorem key (x : W) : decode (board x)=x := by
  have l : widthAt (board x)=x.length := by
    rw [widthAt,Spot.Free.public_data,Spot.Free.length];omega
  have t := Spot.Free.encoded x
  change code x=fragment false++chunks x at t
  unfold decode
  apply List.ext_getElem
  · simp [l]
  intro i _ e
  rw [List.getElem_map,List.getElem_range,Spot.Free.public_data,t,
    Assignment.get,List.getElem?_append_right (by rw [(part _).1];unfold place;omega),
    (part _).1,show place i-14=8+14*i from by unfold place;omega]
  exact current _ _ e

theorem public_fp : decode∈FP := by
  have d : data∈FP := Elevator.Middle.col_fp false
  have l : UnaryFn widthAt := ((UnaryFn.length d).sub (UnaryFn.const 14)).div (UnaryFn.const 14)
  have j : UnaryFn (fun z => place (pairSnd z).length) :=
    (UnaryFn.const 22).add ((UnaryFn.const 14).mul UnaryFn.index)
  have h := getBit_mem_FP (mem_FP_comp pairFst_mem_FP d) j
  unfold decode
  apply bitwise_mem_FP l.mem_FP h
  intro z i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,Assignment.get]

theorem footprint (x : W) : (board x).length=42*x.length+54 := by
  simp only [board,NameSwap.panel,NameSwap.jobsFor,Elevator.Middle.board,Elevator.Middle.jobs,
    Elevator.Middle.wire,Elevator.Middle.both,pair_length,List.length_cons,List.length_nil,
    List.length_replicate,Spot.Free.length];omega

def blind (b : Bool) (x : W) :=
  pair (Elevator.Middle.originalBoard b) (NameSwap.jobsFor (code x))

theorem independent (b : Bool) (x : W) :
    Elevator.Middle.compress (blind b x)=board x ∧ decode (board x)=x :=
  ⟨NameSwap.raw _ _,key _⟩

end
end KnotRoundTrip.Next.Residue
