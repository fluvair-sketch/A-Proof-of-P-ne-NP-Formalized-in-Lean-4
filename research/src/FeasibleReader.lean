import FeasibleMany

/-! A reader is only required to be continuous on the actual closure
of printed test results. The bit of an NP predicate extends precisely
when it belongs to P. For word functions one obtains the exact inverse-
image criterion, which is deliberately weaker than membership in FP. -/
namespace KnotRoundTrip.Next.Feasible
open Complexity Complexity.SAT BarrierRoundTrip Filter Topology
open Stars (W)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

theorem included (x : W) : printed x∈layer :=
  ⟨pure x,by funext T;exact decide_eq_decide.mpr Iff.rfl⟩

theorem identified :
    _root_.closure (Set.range printed)=layer ∧ IsCompact layer := by
  have e : front Set.univ=layer := by
    ext p
    exact ⟨fun ⟨u,t,_⟩ => ⟨_,t⟩,fun ⟨u,t⟩ => ⟨u,t,univ_mem⟩⟩
  exact ⟨by rw [←Set.image_univ,closure,e],e ▸ compact _⟩

def reads (D : Language) :=
  ∃ f : Point → Bool, ContinuousOn f layer ∧ ∀ x, f (printed x)=true ↔ x∈D

theorem forced {f : Point → Bool} (c : ContinuousOn f layer)
    {D : Language} (t : ∀ x, f (printed x)=true ↔ x∈D) (u : Ultrafilter W) :
    f (point u)=true ↔ D∈u := by
  have a : Tendsto printed (u : Filter W) (𝓝[layer] (point u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tends u,Eventually.of_forall included⟩
  have cl : Tendsto (f ∘ printed) (u : Filter W) (𝓝 (f (point u))) :=
    (c (point u) ⟨u,rfl⟩).tendsto.comp a
  have b : ∀ᶠ x in (u : Filter W), f (printed x)=f (point u) :=
    cl.eventually ((isOpen_discrete ({f (point u)} : Set Bool)).eventually_mem (by simp))
  constructor
  · intro v
    exact b.mono fun x h => (t x).mp (h.trans v)
  intro v
  obtain ⟨x,e,h⟩ := (b.and (show ∀ᶠ x in (u : Filter W),x∈D from v)).exists
  exact e.symm.trans ((t x).mpr h)

theorem reader (D : Language) : reads D ↔ D∈P := by
  refine ⟨?_,fun h => ⟨fun p => p ⟨D,h⟩,(continuous_apply _).continuousOn,
    fun _ => decide_eq_true_iff⟩⟩
  rintro ⟨f,c,t⟩
  by_contra n
  obtain ⟨⟨_,u,v,a,b,p,q⟩⟩ := (blocked _).mpr n
  have e := (forced c t u).mpr p
  rw [a,←b] at e
  exact q ((forced c t v).mp e)

theorem transform (f : W → W) :
    (∃ g : Point → Point, ContinuousOn g layer ∧ Set.MapsTo g layer layer ∧
      ∀ x, g (printed x)=printed (f x)) ↔ ∀ D∈P, f ⁻¹' D∈P := by
  constructor
  · rintro ⟨g,c,_,e⟩ D h
    apply (reader _).mp
    refine ⟨fun p => g p ⟨D,h⟩,(continuous_apply _).comp_continuousOn c,fun x => ?_⟩
    change g (printed x) ⟨D,h⟩=true ↔ _
    rw [e]
    exact decide_eq_true_iff
  intro h
  let g := fun p : Point => fun t : ↥P => p ⟨f ⁻¹' t.val,h _ t.property⟩
  have c : Continuous g := continuous_pi fun _ => continuous_apply _
  refine ⟨g,c.continuousOn,?_,fun x => ?_⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.map f,by funext t;exact decide_eq_decide.mpr Iff.rfl⟩
  funext t;exact decide_eq_decide.mpr Iff.rfl

theorem no_bad_word (D : Language) (x : W) : ¬ambiguous D (printed x) := by
  have k : ({x} : Language)∈P :=
    FPPred.mem_P (Board.eq_fp id_mem_FP (constFn_mem_FP x))
  have concentrates (u : Ultrafilter W) (h : point u=printed x) : ({x} : Language)∈u :=
    (decide_eq_decide.mp (congrFun h ⟨_,k⟩)).mpr rfl
  rintro ⟨u,v,p,q,s,t⟩
  obtain ⟨y,l,b⟩ := (show ∀ᶠ z in (u : Filter W),z∈D ∧ z=x from
    inter_mem s (concentrates u p)).exists
  exact t (mem_of_superset (concentrates v q) (Set.singleton_subset_iff.mpr (b ▸ l)))

theorem exact_question :
    (reads obstruction ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬reads obstruction) ∧
    ¬∃! p, ambiguous obstruction p := by
  rw [reader]
  exact ⟨⟨Spot.Ordered.complete_problem.2.1.2.P_eq_NP_of_mem_P,
    fun e => e.symm ▸ Spot.Ordered.complete_problem.2.1.1⟩,
    Spot.Ordered.complete_problem.2.2,cardinal.2.2⟩

end
end KnotRoundTrip.Next.Feasible
