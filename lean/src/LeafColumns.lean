import LeafRange

/-! Give both alternatives exactly the same right column, including
one final forced row. Nothing outside the source is transmitted.
On this pair even a separately displayed right column leaks nothing. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def lastColumn (p : W) := List.replicate (p.length+5) false ++ [true]
def publicBoard (p : W) (d : Bool) := print (p++ending d) (lastColumn p)
def raw (p : W) (d : Bool) := hull (publicBoard p d)

theorem columns (p : W) (d : Bool) :
    col false (publicBoard p d)=p++ending d ∧ col true (publicBoard p d)=lastColumn p :=
  Overall.actual _ _
theorem count_at (p : W) (d : Bool) : N (publicBoard p d)=p.length+6 := by
  rw [N,(columns _ _).1,List.length_append];rfl
theorem last_at (p : W) (d : Bool) :
    Assignment.get (p++ending d) (p.length+5)=false ∧
    Assignment.get (lastColumn p) (p.length+5)=true := by
  rw [Assignment.get,Assignment.get,List.getElem?_append_right (by omega),
    lastColumn,List.getElem?_append_right (by rw [List.length_replicate]),
    List.length_replicate,Nat.sub_self,show p.length+5-p.length=5 from by omega];exact ⟨rfl,rfl⟩
theorem open_row (p : W) (h : i<p.length+5) :
    Assignment.get (lastColumn p) i=false := by
  simp [Assignment.get,lastColumn,List.getElem?_append_left (show i<(List.replicate
    (p.length+5) false).length by simpa using h),h]

theorem valid (p : W) (d : Bool) : canonical (publicBoard p d) := by
  have n := count_at p d
  obtain ⟨u,v⟩ := columns p d
  refine ⟨by rw [u,v];rfl,by rw [n,v];simp [lastColumn],?_,by omega,?_⟩
  · intro i l
    by_cases h : i<p.length+5
    · refine ⟨true,?_⟩;rw [observed,v];exact open_row _ h
    have e : i=p.length+5 := by omega
    refine ⟨false,?_⟩;rw [observed,u,e];exact (last_at p d).1
  refine ⟨true,?_⟩
  rw [observed,v,n,show p.length+6-1=p.length+5 from rfl,(last_at p d).2]
  decide

theorem pressed (p : W) (d : Bool) :
    raw p d∈ThreeSAT.language ∧ compress (raw p d)=publicBoard p d :=
  ⟨(hull_truth _).mpr (valid p d).2.2.1,restored (valid p d)⟩
theorem right_fp : lastColumn∈FP :=
  Cobham.appendFn_mem_FP
    (((UnaryFn.length id_mem_FP).add (UnaryFn.const 5)).replicate_mem_FP false)
    (constFn_mem_FP [true])
theorem board_fp (d : Bool) : (fun p => publicBoard p d)∈FP :=
  print_fp (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP (ending d))) right_fp
theorem raw_fp (d : Bool) : (fun p => raw p d)∈FP := mem_FP_comp (board_fp d) base_fp
theorem length_at (p : W) (d : Bool) :
    (publicBoard p d).length=12+3*(p.length+6) := by
  have k := word_size (raw p d)
  rw [←scale,(pressed _ _).2,count_at] at k;exact k
theorem prefix_at (p : W) (d : Bool) :
    (publicBoard p d).take (place p.length)=preamble++doubleBits p ∧
    (publicBoard p d)[place p.length]?=some d := by
  have j : p.length<(p++ending d).length := by rw [List.length_append];simp [ending]
  have h := take_col (p++ending d) (lastColumn p) j
  rw [List.take_left,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self] at h
  exact h
theorem first_bit (p : W) : Cache.Cut (publicBoard p false) (publicBoard p true) (place p.length) :=
  ⟨(length_at _ _).trans (length_at _ _).symm,(prefix_at _ _).1.trans (prefix_at _ _).1.symm,
    by rw [length_at,place];omega,by rw [(prefix_at _ _).2,(prefix_at _ _).2];decide⟩
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
