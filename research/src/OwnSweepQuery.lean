import OwnSweepQueryData

/-! One existential string holds both the old code and the extra
selector. The matrix rechecks each decoded length independently.
Only the original row remains universally quantified. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode Cobham
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

variable (R : Bits → Prop) (F : Bits → Bits)

private def matrix (a : ℕ) (g : Bits → Bits) : Language :=
  {z | let x := pairFst (pairFst z)
       let p := g x
       let witness := pairSnd (pairFst z)
       let c := pairFst witness
       let r := pairSnd witness
       let row := pairSnd z
       p∈Shore.dom ∧ c.length≤x.length^a ∧ r.length≤8*(p.length+1) ∧
         R (pair p r) ∧ Select.absent c (F (pair p r)) ∧
         (row[0]?.getD false=true ∨ Shore.rawTest p c row=[true])}

private theorem matrix_P (r : FPPred R) (f : F∈FP) (a : ℕ) {g : Bits → Bits} (hg : g∈FP) :
    matrix R F a g∈Complexity.P := by
  have outer := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have input := mem_FP_comp outer hg
  have witness := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have code := mem_FP_comp witness pairFst_mem_FP
  have extra := mem_FP_comp witness pairSnd_mem_FP
  have fee := FPPred.le (UnaryFn.length code) ((UnaryFn.length outer).pow_const a)
  have room := FPPred.le (UnaryFn.length extra)
    ((UnaryFn.const 8).mul ((UnaryFn.length input).add (UnaryFn.const 1)))
  have key := mem_FP_pair input extra
  have miss := Select.absent_fp code (mem_FP_comp key f)
  have tag := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have worker := mem_FP_comp (mem_FP_pair (mem_FP_pair input code) pairSnd_mem_FP)
    (uniformCompactWorker_mem_FP actualMeteredPhaseWord_mem_FP 2)
  have keep := tag.or (nativeStepWordEq_FP worker (constFn_mem_FP [true]))
  exact ((uniformCompactDomain_FP.comp input).and
    (fee.and (room.and ((r.comp key).and (miss.and keep))))).mem_P

private def size (a : ℕ) : Polynomial ℕ :=
  Polynomial.C 2*Polynomial.X^a+Polynomial.C 2+
    Polynomial.C 8*(Polynomial.X+Polynomial.C 1)

private theorem bound (r : FPPred R) (f : F∈FP) (a : ℕ) (g : Bits → Bits)
    (hg : g∈FP) (short : ∀ x, (g x).length≤x.length) :
    {x | job R F (x.length^a) (g x)}∈SigmaP 2 := by
  obtain ⟨q,contract⟩ := Shore.contract
  rw [show (2 : ℕ)=1+1 from rfl,SigmaP_succ,PiP_one]
  refine ⟨size a,polyForallLang q (matrix R F a g),
    ⟨q,_,matrix_P R F r f a hg,rfl⟩,?_⟩
  ext x
  simp only [Set.mem_ofPred_eq,mem_polyExistsLang,mem_polyForallLang,matrix,
    pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨valid,c,len,pass,b,room,allowed,miss⟩
    refine ⟨pair c b,?_,?_⟩
    · rw [pair_length]
      simp only [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_X,Polynomial.eval_C]
      have small := short x
      omega
    intro row _
    rw [pairFst_pair,pairSnd_pair]
    refine ⟨valid,len,room,allowed,miss,?_⟩
    cases e : row[0]?.getD false with
    | true => exact Or.inl rfl
    | false =>
      right
      by_cases width : row.length=Shore.width (g x)
      · exact pass row width e
      exact ((Shore.applies _ _ _).mp (contract.off _ _ _ valid width)).2
  rintro ⟨witness,_,test⟩
  obtain ⟨valid,len,room,allowed,miss,_⟩ := test [] (Nat.zero_le _)
  refine ⟨valid,pairFst witness,len,?_,pairSnd witness,room,allowed,miss⟩
  intro row width keep
  have small : (g x).length≤(pair x witness).length := (short x).trans (by rw [pair_length];omega)
  have inside : row.length≤q.eval (pair x witness).length :=
    width.le.trans ((contract.bound _).trans (polynomial_eval_mono_nat q small))
  exact (test row inside).2.2.2.2.2.resolve_left (fun h => Bool.false_ne_true (keep.symm.trans h))

theorem padded (r : FPPred R) (f : F∈FP) :
    {z | job R F z.length (pairFst z)}∈SigmaP 2 := by
  simpa only [pow_one] using bound R F r f 1 pairFst pairFst_mem_FP pairFst_length_le

theorem fixed (r : FPPred R) (f : F∈FP) (a : ℕ) :
    {p | job R F (p.length^a) p}∈SigmaP 2 :=
  bound R F r f a id id_mem_FP (fun _ => le_rfl)

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.padded
#print axioms CoastlineQ.Own.Sweep.fixed
