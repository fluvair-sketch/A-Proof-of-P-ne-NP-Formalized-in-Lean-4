import Counterplay
import Boundary

/-!
# Local convergence need not preserve an outer boundary

All padded incident bits are included in a point. No decoder is permitted
to request a coordinate defined by the unknown length of the finite board.
-/
namespace ContextLimit
open DoubleRail Counterplay Filter Topology
open scoped Classical
noncomputable section

def code (r : DoubleRail.Reading) :=
  Encodable.encode [r.triple 0,r.triple 1,r.triple 2,r.l0,r.l1,r.r0,r.r1]

abbrev Point := Vertex → ℕ

def profile (X : Board) : Point := fun v => code (DoubleRail.read X v)

def armSet (b : Bool) : Set Point :=
  {p | ∃ X r, bounded (2*r) X ∧ legal b X ∧ p = profile X}

/-- Fixed coordinates agree eventually, including unasked coordinates. -/
theorem eventually_same (u : Route) (b : Bool) (v : Vertex) :
    ∀ᶠ r in atTop, DoubleRail.read (half u r b) v = DoubleRail.read (ray u) v := by
  cases v with
  | base c => exact Eventually.of_forall fun r => read_base _ (by unfold reach;split <;> omega) _
  | level i a =>
    exact (eventually_gt_atTop i).mono fun r h => early _ _ _ _ (by unfold reach;split <;> omega)

theorem converges (u : Route) (b : Bool) :
    Tendsto (fun r => profile (half u r b)) atTop (𝓝 (profile (ray u))) :=
  tendsto_pi_nhds.mpr fun v => tendsto_nhds_of_eventually_eq
    ((eventually_same u b v).mono fun _ eq => congrArg code eq)

theorem both (u : Route) : profile (ray u) ∈ closure (armSet false) ∩ closure (armSet true) := by
  have near (b : Bool) : profile (ray u) ∈ closure (armSet b) := by
    apply mem_closure_of_tendsto (converges u b)
    refine Eventually.of_forall fun r => ⟨_,r+1,?_,(valid u r b).2,rfl⟩
    rw [Nat.mul_succ];exact (valid _ _ _).1
  exact ⟨near false,near true⟩

/-- No continuous test on the fixed-point observation product can return
all finite phases, even just on the two truncations of ONE chosen route. -/
theorem not_continuous (u : Route) (f : Point → Bool)
    (ok : ∀ r b, f (profile (half u r b)) = b) : ¬ ContinuousAt f (profile (ray u)) := by
  intro h
  have eq (b : Bool) : f (profile (ray u)) = b := by
    have conv := h.tendsto.comp (converges u b)
    exact tendsto_nhds_unique conv (tendsto_nhds_of_eventually_eq
      (Eventually.of_forall fun r => ok r b))
  exact Bool.false_ne_true ((eq false).symm.trans (eq true))

/-- One more coordinate suffices on classical history data. There is no
claim that it is computable from a public query without that data. -/
def lifted (b : Bool) : Set (Point × Bool) :=
  {z | ∃ X r, bounded (2*r) X ∧ legal b X ∧ z = (profile X,Boundary.total X (2*r))}

theorem separated : Disjoint (closure (lifted false)) (closure (lifted true)) := by
  have closed (b : Bool) : closure (lifted b) ⊆ {z : Point × Bool | z.2 = b} := by
    apply closure_minimal
    · rintro _ ⟨X,r,h,l,rfl⟩
      exact Boundary.reads X _ r h l
    · exact isClosed_eq continuous_snd continuous_const
  exact Set.disjoint_left.mpr fun z hl hr =>
    Bool.false_ne_true ((show z.2 = false from closed _ hl).symm.trans (closed _ hr))

/-- A general compactness check for unbounded dynamic designs. When the
variables are fixed, binary, and each constraint reads finitely many of
them, an infinite support-level contradiction has a finite obstruction. -/
theorem finite_trap {V T : Type} (scope : V → Finset T) (pass : V → (T → Bool) → Prop)
    (locality : ∀ v x y, (∀ t ∈ scope v, x t = y t) → pass v x → pass v y)
    (noglobal : ¬ ∃ x, ∀ v, pass v x) :
    ∃ D : Finset V, ¬ ∃ x, ∀ v ∈ D, pass v x := by
  by_contra no
  have each (D : Finset V) : ∃ x, ∀ v ∈ D, pass v x :=
    Classical.byContradiction fun bad => no ⟨D,bad⟩
  choose x works using each
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset V))
  have stable (t : T) : ∃ a : Bool, ∀ᶠ D in U, x D t = a := by
    apply (Ultrafilter.eventually_exists_iff (f:=U) (P:=fun a D => x D t = a)).mp
    exact Eventually.of_forall fun D => ⟨_,rfl⟩
  choose z hz using stable
  apply noglobal
  refine ⟨z,fun v => ?_⟩
  have same : ∀ᶠ D in U, ∀ t ∈ scope v, x D t = z t :=
    (eventually_all_finset _).mpr fun t _ => hz t
  obtain ⟨D,h,inD⟩ := (same.and ((eventually_finset_mem_atTop v).filter_mono hU)).exists
  exact locality v (x D) z h (works D v inD)
end
end ContextLimit
