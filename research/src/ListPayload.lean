import ListCost
import TallyDecode
import RowCodec

/-! Run an arbitrary ordinary FP list of queries, paired with
an equally long string of data. No restriction on query lengths
besides the supplied FP generator. -/
namespace KnotRoundTrip.Next.BatchRead
open Complexity Tally
open scoped Classical
noncomputable section
open Complexity.SAT
open Sparse (rule)

def page (f g : W → W) (x : W) : Plan :=
  (List.range (f x).length).map (fun i => (g (pair x (rule i)),Assignment.get (f x) i))
def piece (f g : W → W) (z : W) :=
  payload (g z)++[true,Assignment.get (f (pairFst z)) (pairSnd z).length]

variable {f g : W → W} (A : BooleanOracle)
theorem serial (a : f∈FP) (b : g∈FP) : (fun x => script (page f g x))∈FP := by
  have u : payload∈FP := RowCodec.flatMap_mem_FP (fun b => [false,b])
  have v := getBit_mem_FP (mem_FP_comp pairFst_mem_FP a) UnaryFn.index
  have k : piece f g∈FP := Cobham.appendFn_mem_FP (mem_FP_comp b u)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) v)
  refine mem_FP_of_eq (flatMap_range_mem_FP k a) ?_
  intro x
  simp only [script,page,List.flatMap_map,piece,entry,pairFst_pair,
    pairSnd_pair,List.length_replicate,rule]

theorem read_at (l : Plan) {i : ℕ} (h : i<l.length) :
    Assignment.get (replies A l) (2*i)=(l[i]).2 ∧
    Assignment.get (replies A l) (2*i+1)=A (l[i]).1 := by
  induction l generalizing i with
  | nil => contradiction
  | cons a l ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      rw [show 2*(i+1)=2*i+2 by omega]
      exact ih (Nat.lt_of_succ_lt_succ h)

def values (A : BooleanOracle) (f g : W → W) (x : W) := replies A (page f g x)
theorem len (f g : W → W) (x : W) :
    (values A f g x).length/2=(f x).length := by
  rw [values,(length_reply _ _).1,page,List.length_map,List.length_range];omega

theorem both (f g : W → W) (x : W) {i : ℕ} (h : i<(f x).length) :
    Assignment.get (column 0 (values A f g x)) i=Assignment.get (f x) i ∧
    Assignment.get (column 1 (values A f g x)) i=A (g (pair x (rule i))) := by
  have a : i<(values A f g x).length/2 := by rw [len];exact h
  rw [col_get 0 a,col_get 1 a,Nat.add_zero]
  have v := read_at A (page f g x) (i:=i) (by simp [page,h])
  simp only [page,List.getElem_map,List.getElem_range] at v
  exact v

theorem column0 (f g : W → W) (x : W) : column 0 (values A f g x)=f x := by
  apply List.ext_getElem (by simp [column,Sparse.word,len])
  intro i p q
  have h := (both A f g x q).1
  simpa only [Assignment.get,List.getElem?_eq_getElem p,
    List.getElem?_eq_getElem q,Option.getD_some] using h

theorem ready {D : Language} (a : f∈FP) (b : g∈FP) (h : D∈P) :
    BarrierRoundTrip.Relative.fast A {x | values A f g x∈D} :=
  efficient A (serial a b) h

end
end KnotRoundTrip.Next.BatchRead
