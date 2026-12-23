import SameCenter

/-! # A single coupled point acts before all fixed polynomial-time input changes

The test may choose its own finite observation level. Every such test uses
the SAME generalized pair. No algorithm has access to either ultrafilter.
-/
namespace Transport
open LivePairs OnePoint AtPoint JointLimit LiveFork SameCenter FixedTests
open UniversalDirection PNP Filter Topology
open PNP.TriangleSimulation (signature)
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

def Center (z : Point) (U : Ultrafilter Pair) := Centered {a | Cross a} z U

theorem at_center (z : Point) : Switch z ↔ ∃ U, Center z U := by
  constructor
  · intro sw
    have diagonal : (z,z) ∈ closure (both '' {a | Cross a}) := by
      choose f hf _ agree using (fun k => pair_at sw k k)
      have l : Tendsto (fun k => profile (f k).1) atTop (𝓝 z) := by
        exact tendsto_pi_nhds.mpr (fun j => tendsto_nhds_of_eventually_eq
          ((eventually_ge_atTop j).mono fun k le => (agree k j le).1))
      have r : Tendsto (fun k => profile (f k).2) atTop (𝓝 z) := by
        exact tendsto_pi_nhds.mpr (fun j => tendsto_nhds_of_eventually_eq
          ((eventually_ge_atTop j).mono fun k le => (agree k j le).2))
      exact mem_closure_of_tendsto (l.prodMk_nhds r)
        (Eventually.of_forall fun i => ⟨f i,hf i,rfl⟩)
    exact (fixed_center _ _).mp diagonal
  · rintro ⟨U,h⟩
    have mem : ∀ᶠ a in (U : Filter Pair), Cross a := h.legal
    exact ⟨mem_closure_of_tendsto h.left (mem.mono fun p hp => ⟨p.1,hp.1,rfl⟩),
      mem_closure_of_tendsto h.right (mem.mono fun p hp => ⟨p.2,hp.2.1,rfl⟩)⟩

variable {z : Point} {U : Ultrafilter Pair}

theorem agrees (h : Center z U) (k : ℕ) : ∀ᶠ p in (U : Filter Pair), same k p := by
  have n : {z k} ∈ 𝓝 (z k) := (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
  have hl : ∀ᶠ p in (U : Filter Pair), profile p.1 k = z k := (h.left.apply_nhds k) n
  have hr : ∀ᶠ p in (U : Filter Pair), profile p.2 k = z k := (h.right.apply_nhds k) n
  exact (hl.and hr).mono fun p hp => (entry_eq _ _ _).mp (hp.1.trans hp.2.symm)

theorem after_rewrite (h : Center z U) {g : Word → Word} (hg : g ∈ Complexity.FP) (k : ℕ) :
    ∀ᶠ a in (U : Filter Pair), signature k (g (packed a.1)) = signature k (g (packed a.2)) := by
  obtain ⟨m,lift⟩ := modulus hg k
  exact (agrees h m).mono fun _ e => lift _ _ e

theorem after_tail (h : Center z U) (s : Word) (k : ℕ) :
    ∀ᶠ p in (U : Filter Pair), view k (LiveFork.append p.1 s) = view k (LiveFork.append p.2 s) := by
  obtain ⟨m,lift⟩ := LiveFork.change s k
  exact (agrees h m).mono fun _ e => lift _ _ e

/-- A parent-level functional vanishes even on the true existence answer.
The forced child, not the parent existence problem, is what changes. -/
theorem parent_zero (h : Center z U) : OneDirection.delta U truth = 0 := by
  have mem : ∀ᶠ a in (U : Filter Pair), Cross a := h.legal
  apply OneDirection.kills
  exact mem.mono (fun a ha => by simp [truth,positive ha.1,positive ha.2.1])

theorem child_one (h : Center z U) (b : Bool) :
    OneDirection.delta U (fun q => truth (child q b)) = 1 := by
  have mem : ∀ᶠ a in (U : Filter Pair), Cross a := h.legal
  apply OneDirection.value
  refine mem.mono fun a ha => ?_
  cases b <;> simp [truth,ha.1.2,ha.2.1.2]

theorem all_rewrites (h : Center z U) {g : Word → Word} (hg : g ∈ Complexity.FP)
    (k : ℕ) (d : List ℕ → F) :
    OneDirection.delta U (fun q => d (signature k (g (packed q)))) = 0 :=
  OneDirection.kills U _ ((after_rewrite h hg k).mono (fun _ eq => congrArg d eq))

theorem child_error (h : Center z U) (b : Bool) (r : Transfer.Reader) :
    OneDirection.delta U (fun q => truth (child q b) - answer r (child q b)) = 1 := by
  have invisible : OneDirection.delta U (fun q => answer r (child q b)) = 0 := by
    apply OneDirection.kills
    exact (after_tail h [b] r.level).mono fun p e =>
      congrArg (fun t => if r.decode t then (1 : F) else 0) e
  change OneDirection.delta U ((fun q => truth (child q b)) - (fun q => answer r (child q b))) = 1
  rw [map_sub,child_one h b,invisible,sub_zero]

/-- One sign at each child means two mismatches, not an odd total XOR
of the two columns. Over F₂ those two ones would cancel. -/
theorem frontier : ArithmeticTransfer.SourceTransfer ↔
    ∃ z U, Center z U ∧ OneDirection.delta U truth = 0 ∧
      (∀ b r, OneDirection.delta U (fun q => truth (child q b) - answer r (child q b)) = 1) ∧
      ∀ g ∈ Complexity.FP, ∀ k (d : List ℕ → F),
        OneDirection.delta U (fun q => d (signature k (g (packed q)))) = 0 := by
  constructor
  · intro src
    obtain ⟨z,hz⟩ := one_switch.mp src
    obtain ⟨U,c⟩ := (at_center z).mp hz
    exact ⟨z,U,c,parent_zero c,child_error c,fun _ hg => all_rewrites c hg⟩
  · rintro ⟨z,U,c,_⟩
    exact one_switch.mpr ⟨z,(at_center z).mpr ⟨U,c⟩⟩
end
end Transport
