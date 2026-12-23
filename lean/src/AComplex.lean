import APairs
import Complexitylib.Classes.NP.Closure

/-! For the trimmed gate, an arbitrary public one-sided computation has
been absorbed into the guard test. The nonzero locus is either empty or
NP-complete. A compact presentation preserving a polynomially readable
zero test would imply P=NP, even with no control over the diagram type. -/
namespace KnotRoundTrip.Next.Ambiguity
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built)
open Plain (sound)
open Stars (W)
open Register (Gate)
open Guard (word)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {g : W → W} {d : Gate} {i : Corner}
def defect (d : Gate) := event (trim d)
def zero (g : W → W) (d : Gate) (i : Corner) : Language :=
  {z | TwistWord.gain (word z) (g (word z)) (trim d) i=0}

theorem condition (d : Gate) (z : W) : z∈defect d ↔ 0<excess d z := by
  change 1 < (TwistWord.positive (word z) (trim d)).card ↔ 0<excess d z
  unfold excess;omega

theorem complement (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x))
    (i : Corner) : zero g d i=(defect d)ᶜ := by
  ext z
  have ok x := safe (b x) (s x)
  change _=0 ↔ z∉event (trim d)
  rw [(detectable b ok z i).1];simp

theorem narrow (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x))
    (z : W) : z∈defect d → z∈event d := by
  rw [condition,(as_pair b s z).2.2]
  exact fun t => t.trans_le (exact b s z).2.1

theorem union (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x))
    (z : W) : z∈SAT.language ↔ ¬misses d z ∨ z∈defect d :=
  (signal b s z).trans (or_congr Iff.rfl (condition d z).symm)

theorem hard (b : ∀ x, Built x (g x)) (p : Public d)
    (s : ∀ x, sound x (g x) (d x)) {v : W} (t : v∈defect d) :
    NPComplete (defect d) := by
  have mem : defect d∈NP := (admits (fast p)).np
  refine ⟨mem,SAT.NPHard_language.of_reduction
    ⟨_,(quick_miss p).ite_mem_FP id_mem_FP (constFn_mem_FP v),fun z => ?_⟩⟩
  by_cases h : misses d z
  · rw [union b s z,ite_eq_left h]
    simp [h]
  rw [ite_eq_right h]
  exact iff_of_true (direct b s z h) t

theorem status (b : ∀ x, Built x (g x)) (p : Public d)
    (s : ∀ x, sound x (g x) (d x)) (i : Corner) :
    (defect d=∅ ∨ NPComplete (defect d)) ∧
    (defect d∈P ↔ P=NP) ∧
    (zero g d i∈P ↔ P=NP) ∧
    (zero g d i∈NP ↔ NP=coNP) := by
  have mem : defect d∈NP := (admits (fast p)).np
  have rare (f : defect d∈P) : P=NP := by
    have q : FPPred (fun z => z∈defect d) := exists_decisionFn_of_mem_P f
    apply SAT.NPHard_language.P_eq_NP_of_mem_P
    exact FPPred.mem_P (((quick_miss p).not.or q).of_iff (fun z => (union b s z).symm))
  have cases' : defect d=∅ ∨ NPComplete (defect d) := by
    rcases (defect d).eq_empty_or_nonempty with e|⟨v,t⟩
    · exact Or.inl e
    exact Or.inr (hard b p s t)
  have dp : defect d∈P ↔ P=NP := ⟨rare,fun e => e.symm ▸ mem⟩
  rw [complement b s i]
  refine ⟨cases',dp,⟨fun j => rare (by simpa using P_compl j),
    fun e => P_compl (dp.mpr e)⟩,?_⟩
  change defect d∈coNP ↔ NP=coNP
  rcases cases' with e|h
  · have eq := rare (FPPred.mem_P ((FPPred.const False).of_iff (fun _ => by simp [e])))
    exact iff_of_true (P_subset_coNP (dp.mpr eq)) (NP_eq_coNP_of_P_eq_NP eq)
  exact h.mem_coNP_iff_NP_eq_coNP

/-- The target test is arbitrary. In particular no target time bound is
assumed for the NP version except the ordinary polynomial certificate bound. -/
theorem printer (b : ∀ x, Built x (g x)) (p : Public d)
    (s : ∀ x, sound x (g x) (d x)) (i : Corner)
    {f : W → W} (printable : f∈FP) {T : Language}
    (agrees : ∀ z, f z∈T ↔ z∈zero g d i) :
    (T∈P → P=NP) ∧ (T∈NP → NP=coNP) := by
  have e : zero g d i ≤ₚ T := ⟨f,printable,fun z => (agrees z).symm⟩
  obtain ⟨_,_,a,c⟩ := status b p s i
  exact ⟨fun h => a.mp (e.mem_P h),fun h => c.mp (e.mem_NP h)⟩

theorem all_reject (b : ∀ x, Built x (g x)) (i : Corner) :
    defect Register.deny=SAT.language ∧ zero g Register.deny i=SAT.languageᶜ := by
  have s x := Register.safe_deny x (g x)
  have e : defect Register.deny=SAT.language := by
    ext z
    have t : misses Register.deny z := rfl
    rw [union b s z];simp [t]
  exact ⟨e,by rw [complement b s i,e]⟩

end
end KnotRoundTrip.Next.Ambiguity
