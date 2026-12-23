import PinnedGate

/-! A fixed two-bit transducer emits the guarded formula. Literal
separators append eight more unary variable units, clause separators
begin the next guard. A final tautology consumes the last guard. -/
namespace BarrierRoundTrip.Pinned
open Complexity Complexity.SAT

def token : W → W
  | [false,true] => List.replicate 16 true ++ [false,true]
  | [true,false] => [true,false] ++ Clause.encode [guardLit]
  | z => z

def pairs (x : W) : W :=
  (List.range (x.length / 2)).flatMap fun i => token ((x.drop (2*i)).take 2)

theorem pairs_fp : pairs ∈ FP := by
  let E := fun z => token (((pairFst z).drop (2*(pairSnd z).length)).take 2)
  have small := take_mem_FP (drop_mem_FP pairFst_mem_FP
    ((UnaryFn.const 2).mul (UnaryFn.length pairSnd_mem_FP))) (UnaryFn.const 2)
  have fe : E ∈ FP := mem_FP_of_bounded_key small (L:=2) (fun _ => List.length_take_le _ _) token
  have len := (UnaryFn.length id_mem_FP).div (UnaryFn.const 2)
  refine mem_FP_of_eq (flatMap_range_mem_FP fe len.mem_FP) fun x => ?_
  simp only [pairs,E,id_eq,List.length_replicate,pairFst_pair,pairSnd_pair]

theorem step (a b : Bool) (x : W) :
    pairs (a :: b :: x) = token [a,b] ++ pairs x := by
  unfold pairs
  rw [show (a::b::x).length / 2 = x.length / 2 + 1 by simp;omega,List.range_succ_eq_map,
    List.flatMap_cons,List.flatMap_map]
  refine congrArg (token [a,b] ++ ·) ?_
  apply congrArg (fun f : ℕ → W => (List.range (x.length/2)).flatMap f)
  funext i
  simp only [Nat.mul_succ,List.drop_succ_cons]

private theorem doubled (d x : W) :
    pairs (doubleBits d ++ x) = doubleBits d ++ pairs x := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    rw [doubleBits_cons,List.cons_append,List.cons_append,step,ih]
    cases a <;> rfl

private theorem shifted (a : Lit) :
    doubleBits (a.mapVar (·+8)).encodeRaw =
      doubleBits a.encodeRaw ++ List.replicate 16 true := by
  simp only [Lit.encodeRaw,Lit.mapVar,Unary.encode,doubleBits_cons,doubleBits_replicate_true,
    Nat.mul_add,List.cons_append]
  rw [List.replicate_add]

private theorem rewrite_clause (c : Clause) (x : W) :
    pairs (Clause.encode c ++ x) = (Clause.mapVar (·+8) c).encode ++ pairs x := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [Clause.encode_cons,List.append_assoc,List.append_assoc,doubled]
    change doubleBits a.encodeRaw ++ pairs (false::true::(Clause.encode c ++ x)) = _
    rw [step,ih]
    change _ = Clause.encode (a.mapVar (·+8) :: Clause.mapVar (·+8) c) ++ pairs x
    rw [Clause.encode_cons,shifted]
    simp only [List.append_assoc]
    rfl

def compileGate (x : W) : W :=
  units.encode ++ (Clause.encode [guardLit] ++ (pairs x ++ (tail.encode ++ [true,false])))

theorem compile_fp : compileGate ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (Cobham.appendFn_mem_FP (constFn_mem_FP _)
    (Cobham.appendFn_mem_FP pairs_fp (constFn_mem_FP _)))

private theorem split_guard (c : Clause) :
    Clause.encode (guardLit :: c) = Clause.encode [guardLit] ++ c.encode := by
  simp only [Clause.encode_cons,Clause.encode_nil,List.append_nil]

private theorem inner_code (φ : CNF) :
    (inner φ).encode = Clause.encode [guardLit] ++
      (pairs φ.encode ++ (tail.encode ++ [true,false])) := by
  induction φ with
  | nil =>
    change CNF.encode [guardLit :: tail] = _
    rw [CNF.encode_cons,split_guard,CNF.encode_nil,List.append_nil,List.append_assoc]
    rfl
  | cons c cs ih =>
    change CNF.encode (translate c :: inner cs) = _
    rw [CNF.encode_cons,CNF.encode_cons,ih,List.append_assoc c.encode,rewrite_clause]
    change _ = Clause.encode [guardLit] ++
      (((Clause.mapVar (·+8) c).encode ++ pairs (true::false::CNF.encode cs)) ++ _)
    rw [step,translate,split_guard]
    simp only [List.append_assoc]
    rfl

theorem compile_correct (φ : CNF) : compileGate φ.encode = (gated φ).encode := by
  rw [gated,CNF.encode_append,inner_code]
  rfl

def toExact (x : W) := ThreeSAT.reduction (compileGate x)
theorem exact_fp : toExact ∈ FP := mem_FP_comp compile_fp ThreeSAT.reduction_mem_FP
theorem exact_correct (φ : CNF) : toExact φ.encode = (exact3 φ).encode := by
  rw [toExact,compile_correct,ThreeSAT.reduction,CNF.decode?_encode]
  rfl

theorem index_unary : UnaryFn (fun x => index x.length) := by
  have l : UnaryFn (fun x => x.length) := UnaryFn.length id_mem_FP
  have t : UnaryFn (fun x => target x.length) :=
    (l.div (UnaryFn.const 2)).add (UnaryFn.const 26)
  have bound (x : W) : 2 ^ Nat.size (target x.length) ≤ 2 * target x.length := by
    have pos : 0 < Nat.size (target x.length) := Nat.size_pos.mpr (by unfold target; omega)
    have prev : 2 ^ (Nat.size (target x.length)-1) ≤ target x.length :=
      Nat.lt_size.mp (by omega)
    calc
      _ = 2 ^ (Nat.size (target x.length)-1+1) := by rw [Nat.sub_add_cancel pos]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 prev
  exact ((UnaryFn.const 2).pow_of_le t.size ((UnaryFn.const 2).mul t) bound).sub t

def finish (x : W) : W := x ++ (fill x.length).encode
theorem finish_fp : finish ∈ FP := by
  let u : W := Clause.encode tail ++ [true,true]
  let v : W := [false,true,true,false]
  have run := ((UnaryFn.const 2).mul index_unary).mem_FP
  have body := Cobham.appendFn_mem_FP (constFn_mem_FP u)
    (Cobham.appendFn_mem_FP run (constFn_mem_FP v))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP id_mem_FP body) fun x => ?_
  simp only [finish,fill,CNF.encode_cons,CNF.encode_nil,Clause.encode_cons',Clause.encode_nil,
    List.append_nil,Lit.pos,Lit.negVar,tail,u,v,id_eq,List.append_assoc]
  rfl

def instanceWord (z : W) := finish (toExact (ThreeSAT.reduction z))
theorem instance_fp : instanceWord ∈ FP := by
  have steps := mem_FP_comp ThreeSAT.reduction_mem_FP exact_fp
  have finalStep := mem_FP_comp steps finish_fp
  exact finalStep

theorem instance_eq {z : W} {φ : CNF} (h : ThreeSAT.reduction z = φ.encode) :
    instanceWord z = (out φ).encode := by
  rw [instanceWord,h,exact_correct,out,CNF.encode_append]
  rfl

end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.pairs_fp
#print axioms BarrierRoundTrip.Pinned.compile_correct
#print axioms BarrierRoundTrip.Pinned.instance_fp
#print axioms BarrierRoundTrip.Pinned.instance_eq
