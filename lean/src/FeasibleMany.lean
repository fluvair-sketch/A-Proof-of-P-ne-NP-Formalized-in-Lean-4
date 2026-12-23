import FeasibleTags

/-! For the public obstruction, even one ambiguous all-P
observation would generate a continuum of distinct ambiguous
observations, each supported on the family of positive instances.
This amplifies a conditional premise; it does not assert that premise. -/
namespace KnotRoundTrip.Next.Feasible
open Complexity Complexity.SAT BarrierRoundTrip Filter
open Stars (W)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def push (q : Ultrafilter ℕ) (a : Stream) (u : Ultrafilter W) :=
  q.bind (fun n => u.map (run (segment a n)))

variable {q : Ultrafilter ℕ} {u v : Ultrafilter W}

theorem paired (q : Ultrafilter ℕ) (a : Stream) (e : point u=point v) :
    point (push q a u)=point (push q a v) := by
  apply (equivalent _ _).mpr
  intro T h
  change (∀ᶠ n in (q : Filter ℕ), run (segment a n) ⁻¹' T∈u) ↔
    (∀ᶠ n in (q : Filter ℕ), run (segment a n) ⁻¹' T∈v)
  exact eventually_congr (Eventually.of_forall fun n =>
    (equivalent _ _).mp e _ (mem_P_preimage (poly _) h))

theorem active (q : Ultrafilter ℕ) (a : Stream) (u : Ultrafilter W) :
    obstruction∈push q a u ↔ SAT.language∈u := by
  have e (n : ℕ) : run (segment a n) ⁻¹' obstruction=SAT.language := by
    ext x
    rw [Set.mem_preimage]
    exact reflects (segment a n) x
  change (∀ᶠ n in (q : Filter ℕ), run (segment a n) ⁻¹' obstruction∈u) ↔ _
  simp only [e,eventually_const]

theorem supported (q : Ultrafilter ℕ) (a : Stream) (u : Ultrafilter W) :
    {z | JointObservation.supported z}∈push q a u := by
  change ∀ᶠ n in (q : Filter ℕ), ∀ᶠ x in (u : Filter W),
    JointObservation.supported (run (segment a n) x)
  exact Eventually.of_forall fun n => Eventually.of_forall fun x => admissible _ _

theorem tag (cofinal : (q : Filter ℕ) ≤ atTop) (a : Stream) (u : Ultrafilter W) (i : ℕ) :
    point (push q a u) ⟨test i,test_P i⟩=a i := by
  have key : test i∈push q a u ↔ a i=true := by
    change (∀ᶠ n in (q : Filter ℕ), ∀ᶠ x in (u : Filter W),
      run (segment a n) x∈test i) ↔ _
    refine Iff.trans (b:=∀ᶠ _ in (q : Filter ℕ), a i=true) ?_ eventually_const
    apply eventually_congr
    exact ((eventually_gt_atTop i).filter_mono cofinal).mono fun _ n =>
      (eventually_congr (Eventually.of_forall fun x => encoded a x n)).trans eventually_const
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans key)

theorem base (h : P≠NP) :
    ∃ u v : Ultrafilter W, point u=point v ∧ SAT.language∈u ∧ SAT.language∉v := by
  have no := mt SAT.NPHard_language.P_eq_NP_of_mem_P h
  obtain ⟨⟨_,u,v,p,q,s,t⟩⟩ := (blocked _).mpr no
  exact ⟨u,v,p.trans q.symm,s,t⟩

theorem multitude (h : P≠NP) :
    ∃ f : Stream → Bad obstruction, Function.Injective f ∧
      (∀ a i, (f a).val ⟨test i,test_P i⟩=a i) ∧
      ∀ a, ∃ u v, point u=(f a).val ∧ point v=(f a).val ∧
        obstruction∈u ∧ obstruction∉v ∧
        {z | JointObservation.supported z}∈u ∧ {z | JointObservation.supported z}∈v := by
  obtain ⟨u,v,e,s,t⟩ := base h
  obtain ⟨q,big⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let F : Stream → Bad obstruction := fun a =>
    ⟨point (push q a u),_,_,rfl,(paired q a e).symm,(active q a _).mpr s,mt (active q a _).mp t⟩
  refine ⟨F,?_,fun a i => tag big a u i,?_⟩
  · intro a b eq
    funext i
    exact (tag big a u i).symm.trans
      ((congrArg (fun p : Bad obstruction => p.val ⟨test i,test_P i⟩) eq).trans (tag big b u i))
  intro a
  exact ⟨_,_,rfl,(paired q a e).symm,(active q a _).mpr s,mt (active q a _).mp t,
    supported _ _ _,supported _ _ _⟩

theorem cardinal :
    (P=NP ↔ IsEmpty (Bad obstruction)) ∧
    (P≠NP ↔ Nonempty (Bad obstruction ≃ Stream)) ∧
    ¬∃! p, ambiguous obstruction p := by
  have same : Nonempty (Bad obstruction) ↔ P≠NP :=
    (blocked _).trans (Spot.Ordered.complete_problem.2.2.symm.trans Positive.Lap.r1_strength)
  refine ⟨?_,?_,?_⟩
  · rw [←not_nonempty_iff,same];exact not_not.symm
  · constructor
    · intro h
      obtain ⟨f,p,_⟩ := multitude h
      obtain ⟨g⟩ := upper obstruction
      exact Function.Embedding.antisymm g ⟨f,p⟩
    rintro ⟨e⟩
    exact same.mp ⟨e.symm (fun _ => false)⟩
  rintro ⟨p,t,unique⟩
  obtain ⟨f,h,_⟩ := multitude (same.mp ⟨⟨p,t⟩⟩)
  have ne : (fun _ : ℕ => false)≠(fun _ => true) :=
    fun e => Bool.false_ne_true (congrFun e 0)
  exact ne (h (Subtype.ext ((unique _ (f _).property).trans
    (unique _ (f _).property).symm)))

end
end KnotRoundTrip.Next.Feasible
