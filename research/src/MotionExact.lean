import MotionDichotomy

/-! On this complete source-only interface, a decision mechanism
under collapse that pays exactly the statutory unit on every input,
including every DP pivotal pair. Conversely a single fixed negative
second challenge suffices for the qualitative target. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

variable {g : W → W} {D : Gate}

def lossless (g : W → W) (D : Gate) := ∀ z, exactAt g true D z

theorem calibrated (b : ∀ x, Built x (g x)) (e : P=NP) :
    ∃ D, Public D ∧ lossless g D := by
  obtain ⟨f,p,h⟩ := BarrierRoundTrip.Boundary.selector_iff.mpr e
  let F := f ∘ emit true
  have t : F∈FP := mem_FP_comp (Expand.fast true) p
  refine ⟨Spot.choose F,Spot.public_choice t,fun z => matches_at b ?_⟩
  have m : Thread.best (emit true z) (F z) :=
    (BarrierRoundTrip.Boundary.one_word _ _).mp (h _)
  intro a
  rw [Spot.choose,decide_eq_true_iff]
  exact ⟨fun q => q.symm ▸ m,fun q => (Thread.max_unique _).unique q m⟩

theorem consistent (b : ∀ x, Built x (g x)) (e : lossless g D) (z : W) :
    z∈revise D ↔ trigger z := by
  have q := (e z).1
  have t := (Plain.cheapest (b _) (D z)).mp (e z).2.1
  have r := Thread.allowed.mpr (valid_both true z).1
  have p : (¬D z (anchor z)=true) ↔ D z (anchor z)=false := by simp
  exact p.trans ((show D z (anchor z)=false ↔ Stars.live (g (emit true z)) (anchor z)
    from ⟨q _ r,t _ r⟩).trans (active b))

theorem none (b : ∀ x, Built x (g x)) (e : lossless g D) (u v : W) :
    ¬lost g D u v := by
  intro q
  obtain ⟨p,h⟩ := (exact_loss b _ _ _).mp q
  have t : ¬D (exhibit u v true) (anchor (exhibit u v true))=true :=
    (consistent b e _).mpr ((turns u v true).mpr ⟨h,.inl rfl⟩)
  rw [same_address] at t;exact t p

theorem uniform (b : ∀ x, Built x (g x)) (e : P=NP) :
    compress∈FP ∧ Public Fold.initial ∧ (∀ z, exactAt g false Fold.initial z) ∧
    ∃ D, Public D ∧ lossless g D ∧
    ∃ r d, ∃ A : TM (r+1), ∃ T, A.DecidesInTime (revise D) T ∧ BigO T (·^d) ∧
      Cache.physical A ∧ DPComplete (observedChange A) ∧
      (∀ z∈Row.legal, z∈revise D ↔ phase z) ∧
      ∀ u v, u∈SAT.language → v∉SAT.language →
        ¬lost g D u v ∧ ∃ t, Break A u v t := by
  obtain ⟨D,p,s⟩ := calibrated b e
  obtain ⟨r,d,A,T,q,t,h,f,_⟩ := any _ (public_test p)
  refine ⟨cost.mpr e,initial_fp,previous b,D,p,s,r,d,A,T,q,t,h,f,
    fun z a => (consistent b s z).trans (intrinsic a).symm,
    fun u v k w => ⟨none b s u v,?_⟩⟩
  exact junction b (fun z => (s z).1) k w (none b s u v) A (Motion.realizes _ q)

theorem extract (b : ∀ x, Built x (g x)) (p : Public D) (s : reliable g true D)
    (v : W) (a : ∀ u∈SAT.language, ¬lost g D u v) : P=NP := by
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  have m : SAT.language ≤ₚ revise D := by
    refine ⟨_,exhibit_fp true id_mem_FP (constFn_mem_FP v),fun u => ?_⟩
    change u∈SAT.language ↔ ¬D (exhibit u v true) (anchor (exhibit u v true))=true
    rw [same_address]
    exact ⟨fun h r => a u h ((exact_loss b u v D).mpr ⟨r,h⟩),fun r =>
      Classical.byContradiction fun t => r (denied b s (fun l => t l.1))⟩
  exact m.mem_P (public_test p)

theorem single_error (b : ∀ x, Built x (g x)) (v : W) :
    (∀ D, Public D → reliable g true D → ∃ u∈SAT.language, wrong g D u v) ↔
      PNP.ArithmeticTransfer.SourceTransfer := by
  rw [Positive.Lap.r1_strength]
  constructor
  · intro h e
    obtain ⟨D,p,s⟩ := calibrated b e
    obtain ⟨u,_,w⟩ := h D p (fun z => (s z).1)
    exact none b s u v w.missed
  intro sep D p s
  by_contra! h
  exact sep (extract b p s v (fun u k t => h u k (certifies b t)))
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
