import OwnNative

/-! Keep every original row with leading tag bit zero and additionally
test one designated row. The outer padding only changes the existential
length bound. Both checks use the original packet and the same code. -/
namespace CoastlineQ.Own.Select
open Complexity Complexity.TM Complexity.CircuitCode Cobham
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

def keep (r : Bits) := r[0]?.getD false = false

def W (a : ℕ) (g : Bits → Bits) : Language :=
  {p | p ∈ Shore.dom ∧ ∃ c : Bits, c.length ≤ p.length^a ∧
    (∀ r : Bits, r.length = Shore.width p → keep r → Shore.rawTest p c r = [true]) ∧
    Shore.rawTest p c (g p) = [true]}

def Wpad (g : Bits → Bits) : Language :=
  {z | let p := pairFst z
       p ∈ Shore.dom ∧ ∃ c : Bits, c.length ≤ z.length ∧
         (∀ r : Bits, r.length = Shore.width p → keep r → Shore.rawTest p c r = [true]) ∧
         Shore.rawTest p c (g p) = [true]}

private def matrix (f g : Bits → Bits) : Language :=
  {z | let p := f (pairFst (pairFst z))
       let c := pairSnd (pairFst z)
       let r := pairSnd z
       p ∈ Shore.dom ∧ (r[0]?.getD false = true ∨ Shore.rawTest p c r = [true]) ∧
         Shore.rawTest p c (g p) = [true]}

private theorem raw_fp {u v r : Bits → Bits} (p : u ∈ FP) (c : v ∈ FP) (row : r ∈ FP) :
    FPPred (fun z => Shore.rawTest (u z) (v z) (r z) = [true]) :=
  nativeStepWordEq_FP (mem_FP_comp (mem_FP_pair (mem_FP_pair p c) row)
    (uniformCompactWorker_mem_FP actualMeteredPhaseWord_mem_FP 2)) (constFn_mem_FP [true])

private theorem matrix_P (f g : Bits → Bits) (hf : f ∈ FP) (hg : g ∈ FP) :
    matrix f g ∈ P := by
  have input := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) hf
  have code := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have tag := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have first := tag.or (raw_fp input code pairSnd_mem_FP)
  have last := raw_fp input code (mem_FP_comp input hg)
  exact ((uniformCompactDomain_FP.comp input).and (first.and last)).mem_P

private theorem level (a : ℕ) (f g : Bits → Bits) (hf : f ∈ FP) (hg : g ∈ FP)
    (size : ∀ z, (f z).length ≤ z.length) :
    {z | f z ∈ Shore.dom ∧ ∃ c : Bits, c.length ≤ z.length^a ∧
      (∀ r : Bits, r.length = Shore.width (f z) → keep r → Shore.rawTest (f z) c r = [true]) ∧
      Shore.rawTest (f z) c (g (f z)) = [true]} ∈ SigmaP 2 := by
  obtain ⟨q,d⟩ := Shore.contract
  rw [show (2 : ℕ) = 1+1 from rfl,SigmaP_succ,PiP_one]
  refine ⟨Polynomial.X^a,polyForallLang q (matrix f g),⟨q,_,matrix_P f g hf hg,rfl⟩,?_⟩
  ext z
  simp only [Set.mem_ofPred_eq,mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X,
    mem_polyForallLang,matrix,pairFst_pair,pairSnd_pair]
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
  rcases (check r bound).2.1 with h | h
  · exact False.elim (Bool.false_ne_true (tag.symm.trans h))
  exact h

theorem in_level (a : ℕ) (g : Bits → Bits) (fp : g ∈ FP) : W a g ∈ SigmaP 2 :=
  level a id g id_mem_FP fp (fun _ => le_rfl)

theorem pad_in_level (g : Bits → Bits) (fp : g ∈ FP) : Wpad g ∈ SigmaP 2 := by
  have h := level 1 pairFst g pairFst_mem_FP fp pairFst_length_le
  simp only [pow_one] at h
  exact h

end
end CoastlineQ.Own.Select
#print axioms CoastlineQ.Own.Select.in_level
#print axioms CoastlineQ.Own.Select.pad_in_level
