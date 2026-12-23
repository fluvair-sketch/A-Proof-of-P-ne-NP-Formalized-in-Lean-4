import OwnSelectProof

/-! A selected query may be nonterminal. Absence uses the same false
default as the native observer, including on a failed evaluation.
The INIT and KEEP tests use the very same existential byte string. -/
namespace CoastlineQ.Own.Select
open Complexity Complexity.TM Complexity.CircuitCode Cobham
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

def absent (c q : Bits) := strictCircuitResult (pair c q) ≠ [true]

theorem absent_fp {u v : Bits → Bits} (hu : u ∈ FP) (hv : v ∈ FP) :
    FPPred (fun z => absent (u z) (v z)) :=
  (nativeStepWordEq_FP (mem_FP_comp (mem_FP_pair hu hv) strictCircuitResult_mem_FP)
    (constFn_mem_FP [true])).not

private theorem strict_true (C : RawCircuit) (q : Bits) :
    strictCircuitResult (pair C.encode q) = [true] ↔ C.eval? q = some true := by
  refine ⟨?_,strictCircuitResult_complete C q true⟩
  intro h
  obtain ⟨D,x,eq,eval⟩ := strictCircuitResult_sound _ _ h
  have code : C.encode = D.encode := by simpa only [pairFst_pair] using congrArg pairFst eq
  have same : C = D := by
    simpa only [RawCircuit.decode?_encode,Option.some.injEq] using congrArg RawCircuit.decode? code
  have arg : q = x := by simpa only [pairSnd_pair] using congrArg pairSnd eq
  rw [same,arg]
  exact eval

theorem absent_iff (C : RawCircuit) (q : Bits) :
    absent C.encode q ↔ Binary.observe C q = false := by
  rw [absent,ne_eq,strict_true,Binary.observe]
  cases C.eval? q with
  | none => simp
  | some b => cases b <;> decide

def Wq (a : ℕ) (g : Bits → Bits) : Language :=
  {p | p ∈ Shore.dom ∧ ∃ c : Bits, c.length ≤ p.length^a ∧
    (∀ r : Bits, r.length = Shore.width p → keep r → Shore.rawTest p c r = [true]) ∧
    absent c (g p)}

def Wqpad (g : Bits → Bits) : Language :=
  {z | let p := pairFst z
       p ∈ Shore.dom ∧ ∃ c : Bits, c.length ≤ z.length ∧
         (∀ r : Bits, r.length = Shore.width p → keep r → Shore.rawTest p c r = [true]) ∧
         absent c (g p)}

private def query_matrix (f g : Bits → Bits) : Language :=
  {z | let p := f (pairFst (pairFst z))
       let c := pairSnd (pairFst z)
       let r := pairSnd z
       p ∈ Shore.dom ∧ (r[0]?.getD false = true ∨ Shore.rawTest p c r = [true]) ∧
         absent c (g p)}

private theorem query_P (f g : Bits → Bits) (hf : f ∈ FP) (hg : g ∈ FP) :
    query_matrix f g ∈ P := by
  have input := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) hf
  have code := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have tag := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have worker := mem_FP_comp (mem_FP_pair (mem_FP_pair input code) pairSnd_mem_FP)
    (uniformCompactWorker_mem_FP actualMeteredPhaseWord_mem_FP 2)
  have first := tag.or (nativeStepWordEq_FP worker (constFn_mem_FP [true]))
  have last := absent_fp code (mem_FP_comp input hg)
  exact ((uniformCompactDomain_FP.comp input).and (first.and last)).mem_P

private theorem query_bound (a : ℕ) (f g : Bits → Bits) (hf : f ∈ FP) (hg : g ∈ FP)
    (size : ∀ z, (f z).length ≤ z.length) :
    {z | f z ∈ Shore.dom ∧ ∃ c : Bits, c.length ≤ z.length^a ∧
      (∀ r : Bits, r.length = Shore.width (f z) → keep r → Shore.rawTest (f z) c r = [true]) ∧
      absent c (g (f z))} ∈ SigmaP 2 := by
  obtain ⟨q,d⟩ := Shore.contract
  rw [show (2 : ℕ) = 1+1 from rfl,SigmaP_succ,PiP_one]
  refine ⟨Polynomial.X^a,polyForallLang q (query_matrix f g),⟨q,_,query_P f g hf hg,rfl⟩,?_⟩
  ext z
  simp only [Set.mem_ofPred_eq,mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X,
    mem_polyForallLang,query_matrix,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨valid,c,len,check,chosen⟩
    refine ⟨c,len,fun r _ => ⟨valid,?_,chosen⟩⟩
    cases h : r[0]?.getD false with
    | true => exact Or.inl rfl
    | false =>
      right
      by_cases width : r.length = Shore.width (f z)
      · exact check r width h
      exact ((Shore.applies _ _ _).mp (d.off _ _ _ valid width)).2
  rintro ⟨c,len,check⟩
  have witness := check [] (Nat.zero_le _)
  refine ⟨witness.1,c,len,?_,witness.2.2⟩
  intro r width tag
  have bound : r.length ≤ q.eval (pair z c).length := by
    rw [width]
    exact (d.bound _).trans (polynomial_eval_mono_nat q
      ((size z).trans (by rw [pair_length]; omega)))
  exact (check r bound).2.1.resolve_left (fun h => Bool.false_ne_true (tag.symm.trans h))

theorem query_level (a : ℕ) (g : Bits → Bits) (fp : g ∈ FP) : Wq a g ∈ SigmaP 2 :=
  query_bound a id g id_mem_FP fp (fun _ => le_rfl)

theorem pad_query_level (g : Bits → Bits) (fp : g ∈ FP) : Wqpad g ∈ SigmaP 2 := by
  have h := query_bound 1 pairFst g pairFst_mem_FP fp pairFst_length_le
  simp only [pow_one] at h
  exact h

end
end CoastlineQ.Own.Select
#print axioms CoastlineQ.Own.Select.absent_fp
#print axioms CoastlineQ.Own.Select.absent_iff
#print axioms CoastlineQ.Own.Select.query_level
#print axioms CoastlineQ.Own.Select.pad_query_level
