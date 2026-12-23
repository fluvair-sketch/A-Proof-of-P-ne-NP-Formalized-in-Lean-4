import PinnedGate

/-! Two ordinary FP operations used to turn the decision tableau into
a circuit with a free input prefix. The split position is found using
two ordinary Cook--Levin calls. Shifting the indices reserves the prefix. -/
namespace BarrierRoundTrip.CodeWindows
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
abbrev W := List Bool

def diff (u v : W) :=
  (List.range u.length).findIdx fun j => decide
    ([(u[j]?).getD false] ≠ [(v[j]?).getD false])

theorem diff_at (p a b : W) :
    diff (p ++ false::a) (p ++ true::b) = p.length := by
  unfold diff
  apply (List.findIdx_eq (show p.length < (List.range (p ++ false::a).length).length by
    simp)).mpr
  constructor
  · simp
  · intro j lt
    rw [List.getElem_range,List.getElem?_append_left lt,List.getElem?_append_left lt]
    simp

theorem diff_fp {u v : W → W} (hu : u ∈ FP) (hv : v ∈ FP) :
    UnaryFn (fun z => diff (u z) (v z)) := by
  have a := getBit_mem_FP (mem_FP_comp pairFst_mem_FP hu) UnaryFn.index
  have b := getBit_mem_FP (mem_FP_comp pairFst_mem_FP hv) UnaryFn.index
  have flag := (Board.eq_fp a b).not
  apply ((UnaryFn.length hu).find flag).of_eq
  intro z
  simp only [diff,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

def shiftToken (m : ℕ) (s : W) :=
  if s = [false,true] then List.replicate (2*m) true ++ s else s

def shift (m : ℕ) (u : W) : W :=
  (List.range (u.length/2)).flatMap fun j => shiftToken m ((u.drop (2*j)).take 2)

theorem shift_fp {m : W → ℕ} {u : W → W} (hm : UnaryFn m) (hu : u ∈ FP) :
    (fun z => shift (m z) (u z)) ∈ FP := by
  let piece := fun w => ((u (pairFst w)).drop (2*(pairSnd w).length)).take 2
  have read : piece ∈ FP := take_mem_FP (drop_mem_FP (mem_FP_comp pairFst_mem_FP hu)
    ((UnaryFn.const 2).mul UnaryFn.index)) (UnaryFn.const 2)
  let E := fun w => shiftToken (m (pairFst w)) (piece w)
  have use : E ∈ FP := (Board.eq_fp read (constFn_mem_FP [false,true])).ite_mem_FP
    (Cobham.appendFn_mem_FP ((UnaryFn.const 2).mul hm.lift).mem_FP read) read
  have len := (UnaryFn.length hu).div (UnaryFn.const 2)
  refine mem_FP_of_eq (flatMap_range_mem_FP use len.mem_FP) fun z => ?_
  simp only [shift,E,piece,List.length_replicate,pairFst_pair,pairSnd_pair]

private theorem step (m : ℕ) (a b : Bool) (x : W) :
    shift m (a::b::x) = shiftToken m [a,b] ++ shift m x := by
  unfold shift
  rw [show (a::b::x).length / 2 = x.length / 2 + 1 by simp;omega,List.range_succ_eq_map,
    List.flatMap_cons,List.flatMap_map]
  refine congrArg (shiftToken m [a,b] ++ ·) ?_
  apply congrArg (fun f : ℕ → W => (List.range (x.length/2)).flatMap f)
  funext j
  simp only [Nat.mul_succ,List.drop_succ_cons]

private theorem doubled (m : ℕ) (d x : W) :
    shift m (doubleBits d ++ x) = doubleBits d ++ shift m x := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    rw [doubleBits_cons,List.cons_append,List.cons_append,step,ih]
    cases a <;> rfl

private theorem shifted (m : ℕ) (a : Lit) :
    doubleBits (a.mapVar (·+m)).encodeRaw =
      doubleBits a.encodeRaw ++ List.replicate (2*m) true := by
  simp only [Lit.encodeRaw,Lit.mapVar,Unary.encode,doubleBits_cons,doubleBits_replicate_true,
    Nat.mul_add,List.cons_append]
  rw [List.replicate_add]

private theorem on_clause (m : ℕ) (c : Clause) (x : W) :
    shift m (c.encode ++ x) = (c.mapVar (·+m)).encode ++ shift m x := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [Clause.encode_cons,List.append_assoc,List.append_assoc,doubled]
    change doubleBits a.encodeRaw ++ shift m (false::true::(Clause.encode c ++ x)) = _
    rw [step,ih]
    change _ = Clause.encode (a.mapVar (·+m) :: Clause.mapVar (·+m) c) ++ shift m x
    rw [Clause.encode_cons,shifted]
    simp [shiftToken,List.append_assoc]

theorem shift_formula (m : ℕ) (φ : CNF) :
    shift m φ.encode = (φ.mapVar (·+m)).encode := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    rw [CNF.encode_cons,List.append_assoc,on_clause,CNF.mapVar_cons,CNF.encode_cons]
    change (c.mapVar (·+m)).encode ++ shift m (true::false::CNF.encode cs) = _
    rw [step,ih,List.append_assoc]
    rfl

end
end BarrierRoundTrip.CodeWindows

#print axioms BarrierRoundTrip.CodeWindows.diff_fp
#print axioms BarrierRoundTrip.CodeWindows.shift_fp
#print axioms BarrierRoundTrip.CodeWindows.shift_formula
