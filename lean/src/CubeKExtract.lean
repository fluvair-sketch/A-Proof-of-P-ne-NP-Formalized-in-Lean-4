import CubeKGate

/-! The return to an explicit program can preserve the entire projected
K15 block. One uniform contest on the public input and the candidate
is enough. The same word supplies all 64 positions. -/
namespace KnotRoundTrip.Next.Saturation.Drop
open Complexity Weave.OddCube BarrierRoundTrip
open Feedback.Native
open scoped Classical
noncomputable section
variable {p c y : W} {R : W → W} {q : Polynomial ℕ}

def sample (q : Polynomial ℕ) (p c y : W) :=
  UniformStack.guess q (KernelNormal.gate Shore.body) (pair p c) (fun _ _ => y)

def completeAt (q : Polynomial ℕ) (p c y : W) :=
  ∀ v : W, v.length≤q.eval (pair p c).length →
    UniformStack.complete q (KernelNormal.gate Shore.body) (pair p c) (fun _ _ => y) v

theorem complete_iff (q : Polynomial ℕ) (p c y : W) :
    completeAt q p c y ↔ sample q p c y=folded q p c :=
  UniformStack.enough q (KernelNormal.gate Shore.body) (pair p c) _ _ le_rfl

theorem actual_sample (l : y.length≤q.eval (pair p c).length) :
    sample q p c y=physical p c y := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [sample,UniformStack.guess,UniformStack.bit,l,true_and,KernelNormal.gate,
    Set.mem_ofPred_eq,physical,normal,demand,decide_eq_true_iff]
  exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl decide_eq_true_iff.symm))

theorem sampled_bad (h : Contract q) (no : p∉Shore.Q)
    (short : c.length≤p.length^3) (l : y.length≤q.eval (pair p c).length) :
    (completeAt q p c y ↔ ¬ demand p c y) ∧
    (output (sample q p c y)=1 ↔ demand p c y) ∧
    (output (sample q p c y)=0xd93 ↔ completeAt q p c y) := by
  rw [complete_iff,actual_sample l,on_bad h no short,physical]
  by_cases test : demand p c y
  · rw [decide_eq_false (not_not.mpr test)]
    have d : normal false ≠ normal true := fun e => nonunit (e ▸ words.1)
    simp [d,words.1,test]
  rw [decide_eq_true test]
  simp [words.2,test]

def takeRow (q : Polynomial ℕ) (R : W → W) (x : W) := (R x).take (q.eval x.length)
theorem take_fp (q : Polynomial ℕ) (fp : R∈FP) : takeRow q R∈FP :=
  take_mem_FP fp ((UnaryFn.length (polyRulerFn_mem_FP q id_mem_FP)).of_eq
    (fun _ => polyRuler_length _ _))

theorem typed (h : Contract q) (p c : W) :
    Shore.width p≤q.eval (pair p c).length :=
  (h.bound p).trans (polynomial_eval_mono_nat q (by rw [pair_length];omega))

theorem bounded_contest (h : Contract q) (a : Crossing.contest R) :
    Crossing.contest (takeRow q R) := by
  intro p dom c
  constructor
  · intro no
    have bad := (a p dom c).mp no
    rw [takeRow,List.take_of_length_le (bad.1.trans_le (typed h p c))]
    exact bad
  exact fun m y => m.2 (y _ m.1)

theorem extract (h : Contract q) (a : Crossing.contest R) (p c : W) :
    let r := takeRow q R (pair p c)
    r.length≤q.eval (pair p c).length ∧ completeAt q p c r ∧
      sample q p c r=folded q p c ∧
      (output (sample q p c r)=1 ↔ Crossing.Full p c) := by
  let r := takeRow q R (pair p c)
  have len : r.length≤q.eval (pair p c).length := List.length_take_le ..
  have equal : sample q p c r=folded q p c :=
    (actual_sample len).trans (project_row h (bounded_contest h a) _ _).symm
  exact ⟨len,(complete_iff ..).mpr equal,equal,
    (congrArg (fun G => output G=1) equal).to_iff.trans (ordinary h _ _)⟩

theorem uniform (h : Contract q) (e : Complexity.P=Complexity.NP) :
    ∃ U∈FP, Crossing.contest U ∧ ∀ p c : W,
      let r := U (pair p c)
      r.length≤q.eval (pair p c).length ∧ completeAt q p c r ∧
        sample q p c r=folded q p c ∧
        (output (sample q p c r)=1 ↔ Crossing.Full p c) := by
  obtain ⟨R,f,a⟩ := Coast.audit h e
  exact ⟨_,take_fp q f,bounded_contest h a,extract h a⟩

end
end KnotRoundTrip.Next.Saturation.Drop
