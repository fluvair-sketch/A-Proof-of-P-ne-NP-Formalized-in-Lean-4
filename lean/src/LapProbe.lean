import LapAnswers

/-! A predetermined address distinct from the maximal candidate.
The public question, the mandatory positive tags and the clock law
are all the original ones. No candidate, witness, or search bit
is used to choose the address. -/
namespace BarrierRoundTrip.Positive.Lap
open Complexity
open Stars (W)
open Thread (candidate best)
open Shores (SAT3 span side repeated)
open Together (Interval)
open scoped Classical
noncomputable section

def probe (x : W) : W := [false,true] ++ List.replicate (2*x.length+4) false

theorem probe_fp : probe ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [false,true])
    ((((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 4)).replicate_mem_FP false)

theorem width (x : W) : (probe x).length = span x := by
  simp [probe,span]

theorem above (x : W) : repeated x false < probe x := by
  change List.Lex (· < ·) (false::false::List.replicate (2*x.length+4) false)
    (false::true::List.replicate (2*x.length+4) false)
  exact List.Lex.cons (List.Lex.rel (by decide))

theorem outside (x : W) : ¬candidate x (probe x) := by
  rintro ⟨_,e|⟨e,_⟩⟩
  · exact (above x).ne e.symm
  · exact Bool.false_ne_true e

theorem probe_yes (x : W) : yes x (probe x) ↔ x ∈ SAT3 := by
  constructor
  · rintro ⟨b,_,cb,le⟩
    exact Classical.byContradiction fun no =>
      (not_lt_of_ge (le.trans ((Thread.zero_case no).2 b cb))) (above x)
  · intro sat
    obtain ⟨h,m,_⟩ := Thread.max_unique x
    have lt : probe x < h := Thread.preferred rfl ((Thread.answer m).1.mpr sat)
      (by rw [width,span];omega)
    exact ⟨h,width x,m.1,lt.le⟩

/-- At the reduction input, ANY valid positive packet is exhaustive,
all four tags are forced and the shared-rung law is satisfiable. -/
theorem ordinary {x w : W} (p : validPacket x (probe x) w) :
    exhaustive x (probe x) w ∧ (∀ s t, listed (probe x) w s t) ∧
    ∀ n (I : Interval), markedLaw (sent (probe x) w) n I.alarm I.stopwatch := by
  have ne : pairFst w ≠ probe x := fun e => outside x (e ▸ p.1.2.1)
  have e := (characterized p).mpr (Or.inl ne)
  refine ⟨e,?_,fun n I => Classical.byContradiction fun fail =>
    outside x ((failure_iff_best e n I).mp fail).1⟩
  obtain ⟨u,v,r,t⟩ := mandatory p
  intro i j
  cases i <;> cases j
  · exact u
  · exact v
  · exact r
  · exact t.mpr (lt_of_le_of_ne p.1.2.2 (Ne.symm ne))

/-- Fix all candidates by using their diagonal packet, preserving
every successful ordinary witness search and all probe answers.
No promise that the diagonal packet is exhaustive away from a maximum. -/
def normalize (f : W → W) (z : W) :=
  if candidate (pairFst z) (pairSnd z) then self z else f z

theorem normalize_fp {f : W → W} (fp : f ∈ FP) : normalize f ∈ FP :=
  (Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).ite_mem_FP self_fp fp

theorem repair (f : W → W) (x a : W) :
    (validPacket x a (normalize f (pair x a)) ↔
      candidate x a ∨ validPacket x a (f (pair x a))) ∧
    (best x a → exhaustive x a (normalize f (pair x a))) ∧
    normalize f (pair x (probe x)) = f (pair x (probe x)) := by
  simp only [normalize,pairFst_pair,pairSnd_pair,ite_eq_right (outside x)]
  by_cases c : candidate x a
  · simp [c,self_test,full_self]
  · have no : ¬best x a := fun h => c h.1
    simp [c,no]

def solved (f : W → W) : Language :=
  {x | validPacket x (probe x) (f (pair x (probe x)))}

theorem reliable {f : W → W} (fp : f ∈ FP) : Boundary.soundSlice (solved f) := by
  have answer := mem_FP_comp (mem_FP_pair id_mem_FP probe_fp) fp
  exact ⟨FPPred.mem_P (valid_fp id_mem_FP probe_fp answer),
    (Boundary.safe_iff _).mpr fun x ok =>
      (probe_yes x).mp ((projection _ _).mp ⟨_,ok⟩)⟩

def miss (f : W → W) (x b : W) := witness x (probe x) b ∧ x ∉ solved f
def missed (f : W → W) : Language := {x | ∃ b, miss f x b}

theorem missed_iff (f : W → W) (x : W) :
    x ∈ missed f ↔ x ∈ SAT3 ∧ x ∉ solved f := by
  change (∃ b, witness x (probe x) b ∧ x ∉ solved f) ↔ _
  rw [exists_and_right,← probe_yes]
  rfl

theorem classification {f : W → W} (fp : f ∈ FP) :
    (missed f = ∅ ∨ NPComplete (missed f)) ∧ (missed f ∈ P ↔ P=NP) := by
  have h := reliable fp
  have eq : missed f = Boundary.unresolved (solved f) := by
    rw [Boundary.remainder h.2]
    exact Set.ext (missed_iff f)
  rw [eq]
  exact (Boundary.dichotomy h).2

theorem copy_example : missed self = SAT3 := by
  ext x
  rw [missed_iff]
  exact and_iff_left (mt (self_test _ _).mp (outside x))

theorem separates : (∀ f ∈ FP, ∃ x, x ∈ missed f) ↔ P≠NP := by
  constructor
  · intro all eq
    obtain ⟨f,run⟩ := uniform.mpr eq
    obtain ⟨x,h⟩ := all f run.1
    obtain ⟨sat,no⟩ := (missed_iff _ _).mp h
    exact no (run.2.1.2 x trivial _ ((probe_yes _).mpr sat)).1
  · intro sep f fp
    by_contra! none
    have eq : solved f = SAT3 := by
      ext x
      exact ⟨fun p => (Boundary.safe_iff _).mp (reliable fp).2 p,
        fun sat => Classical.byContradiction fun no => none x ((missed_iff _ _).mpr ⟨sat,no⟩)⟩
    have p : SAT3 ∈ P := eq ▸ (reliable fp).1
    exact sep (SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P p)

end
end BarrierRoundTrip.Positive.Lap
#print axioms BarrierRoundTrip.Positive.Lap.probe_yes
#print axioms BarrierRoundTrip.Positive.Lap.ordinary
#print axioms BarrierRoundTrip.Positive.Lap.repair
#print axioms BarrierRoundTrip.Positive.Lap.classification
#print axioms BarrierRoundTrip.Positive.Lap.copy_example
#print axioms BarrierRoundTrip.Positive.Lap.separates
