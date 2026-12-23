import LiftCover

/-! A uniform FP implementation, including the computation of every bit
of the optimal address. The domain is *all* finite middle inputs and the
right expansion is Elevator.Middle.rightBoard. No complexity hypothesis. -/
namespace KnotRoundTrip.Next.LiftAnswers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

variable {m a : W → W} {j : W → ℕ}

theorem can_fp (p : m∈FP) (b : Bool) (t : UnaryFn j) :
    FPPred (fun z => can (m z) b (j z)) := by
  have zer := FPPred.eq t (UnaryFn.const 0)
  have prev := t.sub (UnaryFn.const 1)
  have ok : FPPred (fun z => fits (m z) (j z-1) b true) := by
    refine ((fits_fp b true).comp (mem_FP_pair p prev.mem_FP)).of_iff fun z => ?_
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  exact (zer.and (FPPred.const (b=true))).or (zer.not.and
    ((mode_fp.comp p).or ((FPPred.le (size_fp.comp p) prev).or ok)))

theorem high_fp (p : m∈FP) (b : Bool) (t : UnaryFn j) :
    (fun z => high (m z) b (j z))∈FP := by
  have r := (can_fp (mem_FP_comp pairFst_mem_FP p) b UnaryFn.index).flag_mem_FP
  unfold high
  apply bitwise_mem_FP t.mem_FP r
  intro z i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem ticket_fp (p : m∈FP) (b : Bool) (t : UnaryFn j) :
    (fun z => ticket (m z) b (j z))∈FP := by
  have u := Carrier.address_fp (mem_FP_comp p right_fast) (high_fp p b t)
  exact u

theorem each {R : W → W → Prop} (p : m∈FP)
    (r : ∀ (u v : W → W), u∈FP → v∈FP → FPPred (fun z => R (u z) (v z))) :
    FPPred (fun z => among (m z) (R z)) := by
  have n : UnaryFn (fun z => bound (m z)) :=
    (UnaryFn.length (mem_FP_comp p right_fast)).add (UnaryFn.const 2)
  apply exists_bool_fp
  intro b
  have a := ticket_fp (mem_FP_comp pairFst_mem_FP p) b UnaryFn.index
  refine (FPPred.exists_lt n (r _ _ pairFst_mem_FP a)).of_iff fun z => ?_
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem wins_fp (p : m∈FP) (q : a∈FP) : FPPred (fun z => wins (m z) (a z)) := by
  have x := mem_FP_comp p right_fast
  apply (Thread.candidate_fp x q).and
  apply FPPred.not
  refine each (R:=fun z h => Thread.candidate (rightBoard (m z)) h ∧
    Thread.leading (a z) h) p ?_
  intro u v g h
  exact (Thread.candidate_fp (mem_FP_comp g x) h).and
    (Thread.leading_fp (mem_FP_comp g q) h)

theorem at_fp (p : m∈FP) (t : UnaryFn j) : FPPred (fun z => setAt (m z) (j z)) := by
  refine each (R:=fun z h => wins (m z) h ∧ Assignment.get h (j z)=true) p ?_
  intro u v g h
  exact (wins_fp (mem_FP_comp g p) h).and (FPPred.getBit h (t.comp g))

theorem solve_fp : solve∈FP := by
  have bits := (at_fp pairFst_mem_FP UnaryFn.index).flag_mem_FP
  unfold solve
  apply bitwise_mem_FP (Shores.span_fp.comp right_fast).mem_FP bits
  intro m i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]

theorem test_solution : pairLang (fun z a => Thread.best (rightBoard z) a)∈P := by
  have same := Board.eq_fp id_mem_FP (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)
  apply FPPred.mem_P
  refine (same.and (wins_fp pairFst_mem_FP pairSnd_mem_FP)).of_iff fun z => ?_
  constructor
  · rintro ⟨e,h⟩;exact ⟨_,_,e,(correct _ _).mp h⟩
  rintro ⟨z,a,rfl,h⟩
  simp only [id_eq,pairFst_pair,pairSnd_pair,true_and]
  exact (correct _ _).mpr h

end
end KnotRoundTrip.Next.LiftAnswers
