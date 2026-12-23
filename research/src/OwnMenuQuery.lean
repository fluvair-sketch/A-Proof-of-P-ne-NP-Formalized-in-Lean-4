import OwnMenuQueryData

/-! One existential code and one universal string suffice. The
universal string is used verbatim for the original KEEP test. For
the extra query pair only its length is used. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode Cobham
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

variable (U : Bits → Bits) (F : Bool → Bits → Bits)

private def matrix (f : Bits → Bits) : Language :=
  {z | let p := f (pairFst (pairFst z))
       let c := pairSnd (pairFst z)
       let r := pairSnd z
       let index := pair p (List.replicate r.length false)
       p∈Shore.dom ∧ (r[0]?.getD false=true ∨ Shore.rawTest p c r=[true]) ∧
         ((U p)[r.length]?.getD false≠true ∨
           Select.absent c (F false index) ∨ Select.absent c (F true index))}

private theorem matrix_P (hu : U∈FP) (hf : ∀ v, F v∈FP) {f : Bits → Bits} (fp : f∈FP) :
    matrix U F f∈Complexity.P := by
  have input := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) fp
  have code := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have tag := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have worker := mem_FP_comp (mem_FP_pair (mem_FP_pair input code) pairSnd_mem_FP)
    (uniformCompactWorker_mem_FP actualMeteredPhaseWord_mem_FP 2)
  have keep := tag.or (nativeStepWordEq_FP worker (constFn_mem_FP [true]))
  have len := UnaryFn.length pairSnd_mem_FP
  have enabled := FPPred.getBit (mem_FP_comp input hu) len
  have index := mem_FP_pair input (len.replicate_mem_FP false)
  have one (v : Bool) := Select.absent_fp code (mem_FP_comp index (hf v))
  have extra := enabled.not.or ((one false).or (one true))
  exact ((uniformCompactDomain_FP.comp input).and (keep.and extra)).mem_P

private theorem bound (hu : U∈FP) (hf : ∀ v, F v∈FP) (a : ℕ) (f : Bits → Bits)
    (fp : f∈FP) (size : ∀ z, (f z).length≤z.length) :
    {z | job U F (z.length^a) (f z)}∈SigmaP 2 := by
  obtain ⟨q,contract⟩ := Shore.contract
  obtain ⟨u,select⟩ := Cobham.output_length_poly_of_mem_FP hu
  rw [show (2 : ℕ)=1+1 from rfl,SigmaP_succ,PiP_one]
  refine ⟨Polynomial.X^a,polyForallLang (q+u) (matrix U F f),
    ⟨q+u,_,matrix_P U F hu hf fp,rfl⟩,?_⟩
  ext z
  simp only [Set.mem_ofPred_eq,mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X,
    mem_polyForallLang,matrix,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨valid,c,len,pass,tests⟩
    refine ⟨c,len,fun r _ => ⟨valid,?_,?_⟩⟩
    · cases h : r[0]?.getD false with
      | true => exact Or.inl rfl
      | false =>
        right
        by_cases width : r.length=Shore.width (f z)
        · exact pass r width h
        exact ((Shore.applies _ _ _).mp (contract.off _ _ _ valid width)).2
    by_cases yes : (U (f z))[r.length]?.getD false=true
    · exact Or.inr (tests _ yes)
    exact Or.inl yes
  rintro ⟨c,len,check⟩
  have outer : (f z).length≤(pair z c).length := (size z).trans (by rw [pair_length];omega)
  refine ⟨(check [] (Nat.zero_le _)).1,c,len,?_,?_⟩
  · intro r width keep
    have room : r.length≤(q+u).eval (pair z c).length := by
      rw [width,Polynomial.eval_add]
      exact (contract.bound _).trans ((polynomial_eval_mono_nat q outer).trans
        (Nat.le_add_right _ _))
    exact (check r room).2.1.resolve_left (fun e => Bool.false_ne_true (keep.symm.trans e))
  intro i on
  have inside : i<(U (f z)).length := by
    by_contra! large
    rw [List.getElem?_eq_none large] at on
    contradiction
  have room : (List.replicate i false).length≤(q+u).eval (pair z c).length := by
    rw [List.length_replicate,Polynomial.eval_add]
    exact inside.le.trans ((select _).trans ((polynomial_eval_mono_nat u outer).trans
      (Nat.le_add_left _ _)))
  have tested := (check _ room).2.2
  rw [List.length_replicate] at tested
  exact tested.resolve_left (fun off => off on)

theorem fixed (hu : U∈FP) (hf : ∀ v, F v∈FP) (a : ℕ) :
    {p | job U F (p.length^a) p}∈SigmaP 2 :=
  bound U F hu hf a id id_mem_FP (fun _ => le_rfl)

theorem padded (hu : U∈FP) (hf : ∀ v, F v∈FP) :
    {z | job U F z.length (pairFst z)}∈SigmaP 2 := by
  simpa only [pow_one] using bound U F hu hf 1 pairFst pairFst_mem_FP pairFst_length_le

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.fixed
#print axioms CoastlineQ.Own.Menu.padded
