import ClockConvert

/-! Arbitrary prespecified sampling instants of odd duration. Reversible
one-bit translation may also inspect x and the address, with one fixed
ordinary program across all lengths. The plan is a parameter of the
specification, not input-dependent nonuniform advice for the program. -/
namespace BarrierRoundTrip.Preset
open Complexity
open Stars (W)
open Thread (Built ports allowed Public marked)
open Weave.OddCube (Corner origin)
open scoped Classical
noncomputable section

abbrev Schedule := W → W → Window
def common (w : Window) : Schedule := fun _ _ => w
def oddSchedule (σ : Schedule) := ∀ x a, (σ x a).shift=true

def uniform (g : W → W) (σ : Schedule) (i : Corner) :=
  ∃ D : W → W → Bool ≃ Bool,
    (∀ z : Bool, Public (fun x a => D x a z)) ∧
    ∀ x, ∀ a ∈ ports x, D x a (elapsedBit (g x) a (σ x a) i)=alarmBit (g x) a (σ x a) i

def atLevel (g : W → W) (σ : Schedule) (i : Corner) (k : ℕ) :=
  ∃ D : Thread.Summary → Bool ≃ Bool,
    ∀ x, ∀ a ∈ ports x, D (Thread.reports k (g x) a) (elapsedBit (g x) a (σ x a) i)=
      alarmBit (g x) a (σ x a) i

theorem calibration {x y a : W} (ok : Built x y) (w : Window)
    (odd : w.shift=true) (i : Corner) (D : Bool ≃ Bool) :
    D (elapsedBit y a w i)=alarmBit y a w i ↔ D false=marked y a := by
  have h := phase_law ok a w i
  rw [odd,Bool.and_true] at h
  rw [bit_equiv,← h]
  exact (by decide : ∀ p q r : Bool, ((p ^^ r)=q) ↔ r=(q ^^ p)) _ _ _

theorem public_not {d : W → W → Bool} (p : Public d) : Public (fun x a => !d x a) := by
  unfold Public at p ⊢
  exact p.not.of_iff (fun _ => by simp)

theorem effective {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x))
    {σ : Schedule} (odd : oddSchedule σ) (i : Corner) :
    uniform g σ i ↔ P = NP := by
  rw [← Plain.uniform_iff fg ok]
  constructor
  · rintro ⟨D,fast,all⟩
    refine ⟨_,fast false,fun x => (Plain.works_iff (ok x) _).mpr ?_⟩
    exact fun a p => (calibration (ok x) _ (odd x a) i _).mp (all x a p)
  · rintro ⟨d,fast,all⟩
    refine ⟨fun x a => switch (d x a),?_,fun x a p => ?_⟩
    · intro z
      cases z
      · have eq : (fun x a => switch (d x a) false)=d := by
          funext x a;exact Bool.false_xor _
        rw [eq];exact fast
      · have eq : (fun x a => switch (d x a) true)=fun x a => !d x a := by
          funext x a
          change (true ^^ d x a)=_
          cases d x a <;> rfl
        rw [eq];exact public_not fast
    · exact (calibration (ok x) _ (odd x a) i _).mpr ((Bool.false_xor _).trans
        ((Plain.works_iff (ok x) _).mp (all x) a p))

theorem observation {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x))
    {σ : Schedule} (odd : oddSchedule σ) (i : Corner) :
    (∃ k, atLevel g σ i k) ↔ P = NP := by
  constructor
  · rintro ⟨k,D,hit⟩
    apply (effective fg ok odd i).mp
    exact ⟨fun x a => D (Thread.reports k (g x) a),
      fun b => Thread.readable k (fun r => D r b) (mem_FP_comp pairFst_mem_FP fg)
        pairSnd_mem_FP,hit⟩
  · intro eq
    obtain ⟨k,d,read⟩ := Thread.exact_if eq
    refine ⟨k,fun v => switch (d v),fun x a p => ?_⟩
    exact (calibration (ok x) _ (odd x a) i _).mpr
      ((Bool.false_xor _).trans (read _ _ (((ok x).2.1 _).mpr (allowed.mp p))))

theorem fixed_clock {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x))
    (w : Window) (i : Corner) :
    uniform g (common w) i ↔ w.shift=false ∨ P = NP := by
  cases h : w.shift
  · refine iff_of_true ?_ (Or.inl rfl)
    refine ⟨fun _ _ => Equiv.refl _,fun z => ?_,fun x a _ => ?_⟩
    · exact FPPred.const _
    · have law := phase_law (ok x) a w i
      rw [h,Bool.and_false] at law
      exact (by decide : ∀ a b : Bool, (a ^^ b)=false → b=a) _ _ law
  · have odd : oddSchedule (common w) := fun _ _ => h
    rw [effective fg ok odd]
    simp

def alarmLang (g : W → W) : Language := {z |
  alarmBit (g (pairFst z)) (pairSnd z) experiment origin=true}

theorem at_pair {g : W → W} (ok : ∀ x, Built x (g x)) (x a : W) :
    pair x a ∈ alarmLang g ↔ Shores.hole (g x) a := by
  simp only [alarmLang,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,(two_instants (ok x) a).1,
    marked,decide_eq_true_eq]

theorem complete {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    coNPComplete (alarmLang g) := by
  constructor
  · let F := fun z => pair (g (pairFst z)) (pairSnd z)
    have fp : F ∈ FP := mem_FP_pair (mem_FP_comp pairFst_mem_FP fg) pairSnd_mem_FP
    have eq : alarmLang g = F ⁻¹' Stars.emptyAt := by
      ext z
      simp only [alarmLang,Set.mem_ofPred_eq,F,Set.mem_preimage,
        (two_instants (ok (pairFst z)) (pairSnd z)).1,marked,Stars.emptyAt,
        pairFst_pair,pairSnd_pair]
      exact decide_eq_true_iff
    rw [eq]
    exact mem_complClass.mpr (mem_NP_preimage fp (mem_complClass.mp Stars.empty_conp))
  · apply SAT.ThreeSAT.NPHard_language.compl.of_reduction
    refine ⟨_,mem_FP_pair id_mem_FP (Shores.repeated_fp false),fun x => ?_⟩
    have v := ((ok x).2.1 (Shores.repeated x false)).mpr List.length_replicate
    change x ∉ Shores.SAT3 ↔ pair x (Shores.repeated x false) ∈ alarmLang g
    rw [at_pair ok,Shores.hole,and_iff_right v,Plain.zero_live (ok x)]

end
end BarrierRoundTrip.Preset
#print axioms BarrierRoundTrip.Preset.calibration
#print axioms BarrierRoundTrip.Preset.effective
#print axioms BarrierRoundTrip.Preset.observation
#print axioms BarrierRoundTrip.Preset.fixed_clock
#print axioms BarrierRoundTrip.Preset.complete
