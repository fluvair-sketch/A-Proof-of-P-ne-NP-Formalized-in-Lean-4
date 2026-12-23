import VLBoxSAT
import Complexitylib.Classes.P.BoundedQuant

/-! Explicit fixed-width unary coordinates. In a valid row / column
request a coordinate r is encoded by r ones followed by k+1-r zeros.
Both complete addresses have only n(k+1) bits apiece. No enumeration of
the (k+1)^n grid points occurs in the individual entry algorithm. -/
namespace VerifierLift.Lattice.Access
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
variable {n k t : ℕ} {x : Word}

def token (j : Fin (k+1)) := List.replicate j.val true ++ false::List.replicate (k-j.val) false

def code : {n : ℕ} → Big n k → Word
  | 0,_ => []
  | n+1,r => token (r 0) ++ code (n:=n) (fun i => r i.succ)

theorem token_len (j : Fin (k+1)) : (token j).length=k+1 := by
  simp [token];omega

theorem code_len (r : Big n k) : (code r).length=n*(k+1) := by
  induction n with
  | zero => simp [code]
  | succ n ih => rw [code,List.length_append,token_len,ih];ring

def atCell (k : ℕ) (w : Word) (i : ℕ) := ((w.drop ((k+1)*i)).takeWhile id).length

theorem start (j : Fin (k+1)) (u : Word) : ((token j++u).takeWhile id).length=j.val := by
  rw [token,List.append_assoc,List.cons_append,
    List.takeWhile_append_of_pos (by intro a h;simpa using (List.eq_of_mem_replicate h))]
  simp

theorem extract (r : Big n k) (i : Fin n) : atCell k (code r) i.val=(r i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [code,atCell,start]
    · have remove (u : Word) : (token (r 0)++u).drop (k+1)=u := by
        simpa only [token_len] using (List.drop_append_length (l₁:=token (r 0)) (l₂:=u))
      rw [code,atCell,Fin.val_succ,Nat.mul_succ,Nat.add_comm ((k+1)*j.val),
        ← List.drop_drop,remove]
      exact ih (fun l => r l.succ) j

def step (x : Word) (t : ℕ) := lengthAt t (x.length+1)
def source (z : Word) := pairFst z
def row (z : Word) := pairFst (pairSnd z)
def column (z : Word) := pairSnd (pairSnd z)
def coord (t : ℕ) (w : Word → Word) (z : Word) :=
  atCell (step (source (pairFst z)) t) (w (pairFst z)) (pairSnd z).length

def unit (t : ℕ) (u : Word) :=
  coord t row u < step (source (pairFst u)) t ∧
    (coord t column u=coord t row u ∨ coord t column u=coord t row u+1)

def bitAt (t : ℕ) (z : Word) (i : ℕ) :=
  let u := pair z (List.replicate i true)
  decide (coord t row u < coord t column u)

def proposed (t : ℕ) (z : Word) :=
  (List.range ((source z).length+1)).map (bitAt t z)

def legal (t : ℕ) (z : Word) :=
  ∀ i < (source z).length+1, unit t (pair z (List.replicate i true))

def nonzero (t : ℕ) (z : Word) :=
  legal t z ∧ ThreeSAT.Witness (source z) (proposed t z)

theorem source_fp : source ∈ FP := pairFst_mem_FP
theorem row_fp : row ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
theorem column_fp : column ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

theorem side_fp (t : ℕ) : UnaryFn (fun z => step (source (pairFst z)) t) :=
  (UnaryFn.const (10*t)).mul ((UnaryFn.length
    (mem_FP_comp pairFst_mem_FP source_fp)).add (UnaryFn.const 1))

theorem coord_fp (t : ℕ) {w : Word → Word} (h : w ∈ FP) : UnaryFn (coord t w) :=
  UnaryFn.leadingTrueLength (drop_mem_FP (mem_FP_comp pairFst_mem_FP h)
    (((side_fp t).add (UnaryFn.const 1)).mul UnaryFn.index))

theorem unit_fp (t : ℕ) : FPPred (unit t) :=
  let r := coord_fp t row_fp
  let c := coord_fp t column_fp
  (FPPred.lt r (side_fp t)).and
    ((FPPred.eq c r).or (FPPred.eq c (r.add (UnaryFn.const 1))))

theorem proposed_fp (t : ℕ) : proposed t ∈ FP :=
  bitwise_mem_FP ((UnaryFn.length source_fp).add (UnaryFn.const 1)).mem_FP
    (FPPred.lt (coord_fp t row_fp) (coord_fp t column_fp)).flag_mem_FP (fun _ _ => rfl)

theorem bit_fp (t : ℕ) : FPPred (nonzero t) := by
  have trial : FPPred (fun z => z ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have cert := trial.comp (mem_FP_pair source_fp (proposed_fp t))
  exact (FPPred.forall_lt ((UnaryFn.length source_fp).add (UnaryFn.const 1))
    (unit_fp t)).and (cert.of_iff (fun z => mem_pairLang_pair _ _ _))

end
end VerifierLift.Lattice.Access
