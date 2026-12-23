import LossPalette
import TwoTopologies

/-! # Keep one joint limit while the number of live directions grows

Inputs are genuine pre-action histories. The tests are on the entire
history, not two marginal reports. `panels` below is a hypothesis, NOT an
unconditional construction of the full P boundary.
-/
namespace AllPatterns
open Filter Topology
open scoped Classical
noncomputable section

abbrev Tape := ℕ → Bool
abbrev Stage (T : Type) := Finset T × ℕ
variable {X T : Type}

def joint (check : T → X → Bool) (x : X) := fun t => check t x

def panels (base : X → ℕ) (label : X → Tape) (check : T → X → Bool) (ok : X → Prop) :=
  ∀ (s : Finset T) (N : ℕ), ∃ pick : Tape → X,
    (∀ a, ok (pick a) ∧ N < base (pick a) ∧ ∀ i < N, label (pick a) i=a i) ∧
    ∀ a b, base (pick a)=base (pick b) ∧ ∀ t ∈ s, check t (pick a)=check t (pick b)

/-- All patterns, on one simultaneous net. Even the *finite* preimages
at any single stage have identical base indices. -/
theorem lift (base : X → ℕ) (label : X → Tape) (check : T → X → Bool) (ok : X → Prop)
    (rich : panels base label check ok) :
    ∃ (U : Ultrafilter (Stage T)) (p : Stage T → Tape → X) (z : T → Bool),
      (∀ s a b, ok (p s a) ∧ base (p s a)=base (p s b)) ∧
      (∀ a, Tendsto (fun s => base (p s a)) U atTop) ∧
      ∀ a, Tendsto (fun s => (joint check (p s a),label (p s a))) U (𝓝 (z,a)) := by
  choose p realize agree using fun s : Stage T => rich s.1 s.2
  obtain ⟨U,le⟩ := Ultrafilter.exists_le (atTop : Filter (Stage T))
  let zero : Tape := fun _ => false
  have stabilizes (t : T) : ∃ b : Bool, ∀ᶠ s in U, check t (p s zero)=b := by
    apply (Ultrafilter.eventually_exists_iff (f:=U) (P:=fun b s => check t (p s zero)=b)).mp
    exact Eventually.of_forall (fun s => ⟨_,rfl⟩)
  choose z hz using stabilizes
  refine ⟨U,p,z,fun s a b => ⟨(realize s a).1,(agree s a b).1⟩,?_,?_⟩
  · intro a;apply tendsto_atTop.2;intro n
    exact ((eventually_ge_atTop ((∅,n):Stage T)).filter_mono le).mono fun s h =>
      h.2.trans (realize s a).2.1.le
  · intro a
    have left : Tendsto (fun s => joint check (p s a)) U (𝓝 z) := by
      apply tendsto_pi_nhds.mpr;intro t;apply tendsto_nhds_of_eventually_eq
      have sup := (eventually_ge_atTop (({t},0):Stage T)).filter_mono le
      exact (sup.and (hz t)).mono fun s h => ((agree s a zero).2 t
        (h.1.1 (Finset.mem_singleton_self t))).trans h.2
    have right : Tendsto (fun s => label (p s a)) U (𝓝 a) := by
      apply tendsto_pi_nhds.mpr;intro i;apply tendsto_nhds_of_eventually_eq
      have sup := (eventually_ge_atTop ((∅,i+1):Stage T)).filter_mono le
      exact sup.mono fun s h => (realize s a).2.2 i h.2
    exact left.prodMk_nhds right

/-- A single fiber contains the entire Cantor space of answer labels. -/
theorem full_fiber (base : X → ℕ) (label : X → Tape) (check : T → X → Bool) (ok : X → Prop)
    (rich : panels base label check ok) :
    ∃ z, ∀ a, (z,a) ∈ closure ((fun x => (joint check x,label x)) '' {x | ok x}) := by
  obtain ⟨U,p,z,valid,_,reach⟩ := lift base label check ok rich
  refine ⟨z,fun a => mem_closure_of_tendsto (reach a) ?_⟩
  exact Eventually.of_forall fun s => ⟨p s a,(valid s a a).1,rfl⟩

/-- Any single joint predicate agreeing with even one fixed answer
coordinate on the relevant domain breaks the all-pattern conclusion. -/
theorem split {base : X → ℕ} {label : X → Tape} {check : T → X → Bool} {ok : X → Prop}
    (t : T) (i : ℕ) (hit : ∀ x, ok x → check t x=label x i) : ¬ panels base label check ok := by
  intro rich
  obtain ⟨p,h,a⟩ := rich {t} (i+1)
  let l : Tape := fun _ => false
  let r : Tape := fun _ => true
  have e := (a l r).2 t (Finset.mem_singleton_self _)
  rw [hit _ (h l).1,hit _ (h r).1,(h l).2.2 i (by omega),(h r).2.2 i (by omega)] at e
  exact Bool.false_ne_true e
end
end AllPatterns
