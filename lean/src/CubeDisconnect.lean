import CubeGeometry

/-! Passing to a genuine real cubical space does not allow a detour:
the continuous projection to coordinate 2 takes only the values 0,1.
A path between the two would have to pass through one half. -/
namespace KnotRoundTrip.Next.Chambers.Geo
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section
variable {s : Bool} {x : W}

theorem discrete {p : Space} (h : p∈cube (boardAt s x)) : p 2=0 ∨ p 2=1 := by
  by_cases e : p 2=0
  · exact .inl e
  right
  by_contra q
  let f := fun b : Bool => Function.update (pick p) 2 b
  have c (b) : corner p (f b) := by
    intro i
    by_cases u : i=2
    · subst i;exact ⟨fun t => (e t).elim,fun t => (q t).elim⟩
    simpa only [f,Function.update_of_ne u] using round p i
  have step : near (f false) (f true) := by
    refine ⟨2,fun i v => ?_⟩
    simp only [f,Function.update_of_ne v]
  have bad := frozen (.step (h.2 _ (c false)) (h.2 _ (c true)) step)
  simp [f] at bad

theorem gap {S : Set Space} (sub : S ⊆ cube (boardAt s x))
    {p q : Space} (u : p∈S) (v : q∈S) (a : p 2=0) (b : q 2=1) :
    ¬IsPreconnected S := by
  intro t
  have f : Continuous (fun z : Space => z 2) := continuous_apply 2
  have mid : (1/2:ℝ)∈Set.Icc (p 2) (q 2) := by rw [a,b];norm_num
  obtain ⟨w,h,m⟩ := t.intermediate_value u v f.continuousOn mid
  change w 2=1/2 at m
  have o := discrete (sub h)
  rw [m] at o
  norm_num at o

theorem apart (s : Bool) {x : W} (p : x∈SAT.language) :
    ¬IsPreconnected (cube (boardAt s x)) := by
  obtain ⟨v,t,b⟩ := (other_vertex s x).mpr p
  exact gap (Set.Subset.refl _) (include_vertex (origin s x)) (include_vertex t)
    (by simp [draw,zero]) (by simp [draw,b])

theorem topology (s : Bool) (x : W) :
    (IsPreconnected (cube (boardAt s x)) ↔ x∉SAT.language) ∧
    (IsConnected (cube (boardAt s x)) ↔ x∉SAT.language) ∧
    (IsPathConnected (cube (boardAt s x)) ↔ x∉SAT.language) := by
  have yes : x∉SAT.language → IsPathConnected (cube (boardAt s x)) :=
    fun h => join ((classification _ _).mpr h) (origin _ _)
  have no : IsPreconnected (cube (boardAt s x)) → x∉SAT.language :=
    fun t p => apart _ p t
  exact ⟨⟨no,fun h => (yes h).isConnected.2⟩,
    ⟨fun h => no h.2,fun h => (yes h).isConnected⟩,
    ⟨fun h => no h.isConnected.2,yes⟩⟩

/-- At the source level this predicate really is NP-complete.
This does not concern the connectivity problem on unrestricted 3-CNFs. -/
def splitSpace (s : Bool) : Language := {x | ¬IsConnected (cube (boardAt s x))}
theorem same_question (s : Bool) : splitSpace s=SAT.language := by
  ext x
  exact (not_congr (topology s x).2.1).trans not_not

theorem hardness (s : Bool) :
    NPComplete (splitSpace s) ∧ (splitSpace s∈P ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ splitSpace s∉P) := by
  rw [same_question]
  have eq : SAT.language∈P ↔ P=NP :=
    ⟨SAT.NPHard_language.P_eq_NP_of_mem_P,fun e => e.symm ▸ SAT.language_mem_NP⟩
  exact ⟨⟨SAT.language_mem_NP,SAT.NPHard_language⟩,eq,
    Positive.Lap.r1_strength.trans (not_congr eq).symm⟩

theorem concurrent (e : P=NP) (s : Bool) :
    splitSpace s∈P ∧ Thread.Public NameSwap.issue ∧
    ∀ x∈SAT.language, ¬IsConnected (cube (boardAt s x)) ∧
        (∀ j, ¬NameSwap.marked false x j ∧ NameSwap.marked true x j) ∧
        (∀ b, ThreeSAT.Witness (NameSwap.label b x) []) := by
  obtain ⟨a,d⟩ := NameSwap.both_signals e
  exact ⟨(hardness s).2.1.mpr e,a,fun x h =>
    ⟨fun u => apart _ h u.2,fun j =>
      ⟨(d _ h j).2.1,(d _ h j).2.2.1⟩,fun _ => NameSwap.empty _ _⟩⟩

end
end KnotRoundTrip.Next.Chambers.Geo
