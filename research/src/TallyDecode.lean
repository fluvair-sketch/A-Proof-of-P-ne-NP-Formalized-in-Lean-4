import TallyCopy
import SparseOrdinary

/-! Ordinary polynomial-time reading of the two interleaved columns.
The finite table is correct for every adaptive query shorter than
the buffer, even when the oracle is an arbitrary subset of tally. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
open SAT
open Sparse (word writes emits counts reads bit rule)

def column (d : ℕ) (w : W) :=
  word (w.length/2) (fun i => Assignment.get w (2*i+d)=true)

theorem column_fp (d : ℕ) : column d∈FP := by
  have g : counts id (fun z : W => z.length/2) :=
    ⟨_,(UnaryFn.length id_mem_FP).div (UnaryFn.const 2),fun _ => rfl⟩
  have j := ((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const d)
  have c : counts (Sparse.ext (X:=W) id) (fun z => 2*z.2+d) :=
    ⟨_,j,fun x => by simp [Sparse.ext,rule]⟩
  have l := bit (Sparse.source (X:=W) id).up c
  exact emits.fp id_mem_FP (writes (p:=fun x i => Assignment.get x (2*i+d)=true) g l)

theorem col_get {w : W} {i : ℕ} (d) (h : i < w.length/2) :
    Assignment.get (column d w) i=Assignment.get w (2*i+d) :=
  Bool.eq_iff_iff.mpr (Sparse.word_at h)

theorem unroll (A : BooleanOracle) (n : ℕ) (w : W) {i : ℕ} (h : i<w.length) :
    Assignment.get (alternate A n w) (2*i)=Assignment.get w i ∧
    Assignment.get (alternate A n w) (2*i+1)=A (ones (n+i)) := by
  induction w generalizing n i with
  | nil => contradiction
  | cons a w ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      have t := ih (n+1) (Nat.lt_of_succ_lt_succ h)
      rw [show n+1+i=n+(i+1) by omega] at t
      rw [alternate,show 2*(i+1)=2*i+2 by omega]
      exact t

theorem recover (A : BooleanOracle) (w : W) : column 0 (alternate A 0 w)=w := by
  have e : (alternate A 0 w).length/2=w.length := by rw [length_alt];omega
  have n : (column 0 (alternate A 0 w)).length=w.length := by simp [column,word,e]
  apply List.ext_getElem n
  intro i k m
  have h := (col_get 0 (w:=alternate A 0 w) (i:=i) (by omega)).trans
    (unroll A 0 w m).1
  simpa only [Assignment.get,List.getElem?_eq_getElem k,List.getElem?_eq_getElem m,
    Option.getD_some] using h

def table (z : W) (w : W) :=
  if w = ones w.length then Assignment.get (column 1 z) w.length else false

theorem allowed : Sparse.permitted table := by
  have x : emits (X:=W) id pairFst := ⟨_,pairFst_mem_FP,fun _ => rfl⟩
  have y : emits (X:=W) id pairSnd := ⟨_,pairSnd_mem_FP,fun _ => rfl⟩
  have a := y.equal y.size.emit
  have b := bit (x.post (column_fp 1)) y.size
  refine reads.final ((a.both b).iff (q:=fun z => table (pairFst z) (pairSnd z)=true) ?_) id_mem_FP
  intro v
  by_cases h : pairSnd v = ones (pairSnd v).length
  · rw [table,ite_eq_left h]
    exact and_iff_right h
  rw [table,ite_eq_right h]
  exact iff_of_false (fun m => h m.1) Bool.false_ne_true

def unary : Language := Set.range ones

theorem true_table {S : Language} (p : S⊆unary) (w u : W) (h : u.length<w.length) :
    table (alternate (Sparse.oracle S) 0 w) u=Sparse.oracle S u := by
  rw [table]
  split
  · rename_i t
    rw [col_get 1 (by rw [length_alt];omega)]
    exact (unroll _ 0 w h).2.trans (congrArg (Sparse.oracle S)
      ((congrArg ones (Nat.zero_add _)).trans t.symm))
  rename_i ne
  have out : u∉S := by
    intro q
    obtain ⟨n,rfl⟩ := p q
    apply ne
    simp [ones]
  simp [Sparse.oracle,out]

end
end KnotRoundTrip.Next.Tally
