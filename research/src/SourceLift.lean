import AllPatterns

/-! # The same exceptional parent, not a new one at every width

`Game` records exactly the interface used by the ordinary pruning
algorithm. A sound win language is the only polynomial-time hypothesis.
The semantic choice of the FIRST failing step is not asked of it.
-/
namespace SourceLift
open LivePairs OnePoint FixedTests AllPatterns LossPalette Filter Topology
open Complexity (Language)
open scoped Classical
noncomputable section
variable {X T : Type}

abbrev Color (s : Finset T) := ↥s → Bool
abbrev Action (n : ℕ) := Fin n → Bool

structure Game (root : X → Query) (label : X → Tape) (check : T → X → Bool) where
  win : Finset T → ℕ → Language
  poly : ∀ s n, win s n ∈ Complexity.P
  sound : ∀ s n q, packed q ∈ win s n → yes q
  run : ∀ (s : Finset T) (n : ℕ) (q : Query), yes q → Run (Color s) (Action n) X
  found : ∀ s n q h d, (run s n q h).wins d → packed q ∈ win s n
  source : ∀ s n q h c i d t, marks (run s n q h) c i d t →
    root ((run s n q h).trace d t) = q
  intrinsic : ∀ s n q h c i d t, marks (run s n q h) c i d t →
    ∀ j : Fin n, label ((run s n q h).trace d t) j.val = i j
  seen : ∀ s n q h c i d t, marks (run s n q h) c i d t →
    ∀ f : ↥s, check f.val ((run s n q h).trace d t) = c f

variable {root : X → Query} {label : X → Tape} {check : T → X → Bool}

def actual (g : Game root label check) (x : X) :=
  ∃ s n q h c i d t, marks (g.run s n q h) c i d t ∧
    packed q ∉ g.win s n ∧ x=(g.run s n q h).trace d t

/-- Uniformly near the prescribed source z. All finite preimages in one
panel share *exactly the same* query, not just a signature. -/
theorem panel (g : Game root label check) {z : Point} (hz : Exceptional z)
    (s : Finset T) (n : ℕ) :
    ∃ (q : Query) (p : Tape → X), yes q ∧ (∀ k ≤ n, profile q k=z k) ∧
      (∀ a, actual g (p a) ∧ root (p a)=q ∧ ∀ k < n, label (p a) k=a k) ∧
      ∀ a b, ∀ t ∈ s, check t (p a) = check t (p b) := by
  obtain ⟨q,h,dead,near⟩ := Palette.avoid hz n (g.win s n) (g.poly s n) (g.sound s n)
  obtain ⟨c,total⟩ := spectrum (g.run s n q h) (fun d ok => dead (g.found s n q h d ok))
  let act (a : Tape) : Action n := fun j => a j.val
  choose d t valid using fun a : Tape => total (act a)
  let p (a : Tape) := (g.run s n q h).trace (d a) (t a)
  refine ⟨q,p,h,near,?_,?_⟩
  · intro a
    exact ⟨⟨s,n,q,h,c,act a,d a,t a,valid a,dead,rfl⟩,g.source _ _ _ _ _ _ _ _ (valid a),
      fun k hk => g.intrinsic _ _ _ _ _ _ _ _ (valid a) ⟨k,hk⟩⟩
  · intro a b f hf
    exact (g.seen _ _ _ _ _ _ _ _ (valid a) ⟨f,hf⟩).trans
      (g.seen _ _ _ _ _ _ _ _ (valid b) ⟨f,hf⟩).symm

/-- Every *given* exceptional parent supports a single joint pre-action
profile with every infinite binary pattern in the fiber. The assertion
is conditional; no exceptional parent is supplied by this result. -/
theorem through (g : Game root label check) {z : Point} (hz : Exceptional z) :
    ∃ d : T → Bool, ∀ a : Tape, (z,d,a) ∈ closure
      ((fun x => (profile (root x),joint check x,label x)) '' {x | actual g x}) := by
  choose q p _live near trueAt together using fun s : Stage T => panel g hz s.1 s.2
  obtain ⟨U,le⟩ := Ultrafilter.exists_le (atTop : Filter (Stage T))
  let zero : Tape := fun _ => false
  have fixed (t : T) : ∃ b : Bool, ∀ᶠ s in U, check t (p s zero)=b := by
    apply (Ultrafilter.eventually_exists_iff (f:=U) (P:=fun b s => check t (p s zero)=b)).mp
    exact Eventually.of_forall (fun s => ⟨_,rfl⟩)
  choose d hd using fixed
  refine ⟨d,fun a => ?_⟩
  have base : Tendsto (fun s => profile (root (p s a))) U (𝓝 z) := by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_nhds_of_eventually_eq
    have sup := (eventually_ge_atTop ((∅,i):Stage T)).filter_mono le
    exact sup.mono fun s h => by
      rw [(trueAt s a).2.1];exact near s i h.2
  have left : Tendsto (fun s => joint check (p s a)) U (𝓝 d) := by
    apply tendsto_pi_nhds.mpr;intro t;apply tendsto_nhds_of_eventually_eq
    have sup := (eventually_ge_atTop (({t},0):Stage T)).filter_mono le
    exact (sup.and (hd t)).mono fun s h => (together s a zero t
      (h.1.1 (Finset.mem_singleton_self t))).trans h.2
  have right : Tendsto (fun s => label (p s a)) U (𝓝 a) := by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_nhds_of_eventually_eq
    have sup := (eventually_ge_atTop ((∅,i+1):Stage T)).filter_mono le
    exact sup.mono fun s h => (trueAt s a).2.2 i h.2
  refine mem_closure_of_tendsto (base.prodMk_nhds (left.prodMk_nhds right)) ?_
  exact Eventually.of_forall fun s => ⟨p s a,(trueAt s a).1,rfl⟩
end
end SourceLift
