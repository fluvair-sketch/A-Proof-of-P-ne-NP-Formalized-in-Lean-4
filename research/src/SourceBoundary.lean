import SourcePortfolio

/-! Both limiting lifts project to exactly the same ultrafilter of
original 3-CNF sources. This is equality on every source subset,
not just on computable subsets. A limiting pair is not a finite
input on which all P tests agree. -/
namespace KnotRoundTrip.Next.Feasible.Source
open Complexity Complexity.SAT BarrierRoundTrip Filter
open PNP.Observation (AgreeOn HasCommonBoundary)
open Stars (W)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def issue (t : Query) := Reserve.node t.1 t.2
def supported : Set Query := {q | q.1∈ThreeSAT.language ∧ forced q.1 q.2}
abbrev Dir := Finset ↥watches × ℕ

structure Limit (u v : Ultrafilter Query) : Prop where
  opposing : target∈u ∧ target∉v
  valid : supported∈u ∧ supported∈v
  agree : ∀ D∈watches, D∈u ↔ D∈v
  shared : u.map Prod.fst=v.map Prod.fst
  large : ∀ n, {x : W | n<x.length}∈u.map Prod.fst
  fresh : {x | JointObservation.supported x}∈u.map issue ∧
          {x | JointObservation.supported x}∈v.map issue
  outputs : ∀ D∈Reserve.tests, D∈u.map issue ↔ D∈v.map issue
  length : (u.map issue).map List.length=(v.map issue).map List.length

theorem exist (h : P≠NP) : ∃ u v, Limit u v := by
  have choosePair (i : Dir) := joint h i.1 (i.2+1)
  choose x a l p r g using choosePair
  let m : Dir → Query := fun i => (x i,p i)
  let n : Dir → Query := fun i => (x i,r i)
  obtain ⟨U,e⟩ := Ultrafilter.exists_le (atTop : Filter Dir)
  let u := U.map m
  let v := U.map n
  have agree (D) (t : D∈watches) : D∈u ↔ D∈v := by
    let z : ↥watches := ⟨D,t⟩
    change (∀ᶠ i in (U : Filter Dir),m i∈D) ↔ (∀ᶠ i in (U : Filter Dir),n i∈D)
    apply eventually_congr
    have a := (eventually_ge_atTop (({z},0) : Dir)).filter_mono e
    exact a.mono fun i k => (g i).2.2.2.2 z (k.1 (Finset.mem_singleton_self _))
  have t : target∈u := by
    change ∀ᶠ i in (U : Filter Dir),m i∈target
    exact Eventually.of_forall fun i => (g i).2.2.1
  have o : targetᶜ∈v := by
    change ∀ᶠ i in (U : Filter Dir),n i∉target
    exact Eventually.of_forall fun i => (g i).2.2.2.1
  refine ⟨u,v,⟨⟨t,Ultrafilter.compl_mem_iff_notMem.mp o⟩,?_,agree,?_,?_,?_,?_,?_⟩⟩
  · constructor
    · change ∀ᶠ i in (U : Filter Dir),m i∈supported
      exact Eventually.of_forall fun i => ⟨a i,(g i).1⟩
    change ∀ᶠ i in (U : Filter Dir),n i∈supported
    exact Eventually.of_forall fun i => ⟨a i,(g i).2.1⟩
  · apply Ultrafilter.ext
    intro D
    exact agree _ (source D)
  · intro k
    change ∀ᶠ i in (U : Filter Dir), k<(x i).length
    exact ((eventually_ge_atTop ((∅,k) : Dir)).filter_mono e).mono fun i ge =>
      lt_of_le_of_lt ge.2 (l i)
  · constructor
    · change ∀ᶠ i in (U : Filter Dir),JointObservation.supported (issue (m i))
      exact Eventually.of_forall fun i => Reserve.legal _ _
    change ∀ᶠ i in (U : Filter Dir),JointObservation.supported (issue (n i))
    exact Eventually.of_forall fun i => Reserve.legal _ _
  · exact fun D t => agree _ (read t)
  apply Ultrafilter.ext
  intro C
  exact agree _ (read (Reserve.lengths C))

theorem exact_boundary :
    (∃ u v, Limit u v) ↔ PNP.ArithmeticTransfer.SourceTransfer := by
  rw [Positive.Lap.r1_strength]
  refine ⟨?_,exist⟩
  rintro ⟨u,v,h⟩ e
  exact h.opposing.2 ((h.agree _ (logical.1.mpr e)).mp h.opposing.1)

end
end KnotRoundTrip.Next.Feasible.Source
