import OwnCubeOriginThreshold

/-! Change all chosen spellings simultaneously, without changing
the page or the eligibility of any charged code. All selected
words may vary independently. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

variable {p c : Bits} {T S : Finset Bits} {I : Type} {g : I → Bits}

def Relabel (p : Bits) (f : Bits → Bits) :=
  ∀ r∈Checks p, f r∈Checks p ∧ Semantic.same p r (f r)

theorem Relabel.replay {f : Bits → Bits} (a : Relabel p f) (sub : S⊆Checks p) :
    c∈cover p (S.image f) ↔ c∈cover p S := by
  constructor
  · intro old
    exact ⟨old.1,fun r h => ((a _ (sub h)).2 c old.1).mpr
      (old.2 _ (Finset.mem_image_of_mem _ h))⟩
  intro ok
  refine ⟨ok.1,fun z m => ?_⟩
  obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp m
  exact ((a _ (sub h)).2 c ok.1).mp (ok.2 r h)

theorem Relabel.core {f : Bits → Bits} (a : Relabel p f) (orig : Core p T) :
    Core p (T.image f) ∧ (T.image f).card=T.card := by
  have sub : T⊆Checks p := fun _ h => checks.mpr (orig.typed _ h)
  have inj : Set.InjOn f T := by
    intro r m s v eq
    have left := (a _ (sub m)).2
    rw [eq] at left
    exact Semantic.unique orig m v (Semantic.compose left (Semantic.reverse (a _ (sub v)).2))
  refine ⟨⟨?_,?_,?_⟩,Finset.card_image_of_injOn inj⟩
  · intro z m
    obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp m
    exact checks.mp (a _ (sub h)).1
  · rintro ⟨d,works⟩
    exact orig.whole ⟨d,covers.mp ((a.replay sub).mp (covers.mpr works))⟩
  intro U small
  let X := T.filter fun z => f z∈U
  have inc : X⊆T := Finset.filter_subset ..
  have low : X⊂T := by
    refine ⟨inc,fun back => small.2 ?_⟩
    intro z m
    obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp m
    exact (Finset.mem_filter.mp (back h)).2
  obtain ⟨d,pass⟩ := orig.face X low
  have all := (a.replay (inc.trans sub)).mpr (covers.mpr pass)
  refine ⟨d,covers.mp (Observation.restriction ?_ all)⟩
  intro z m
  obtain ⟨r,h,e⟩ := Finset.mem_image.mp (small.1 m)
  exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨h,e.symm ▸ m⟩,e⟩

def rename (p : Bits) (g name : I → Bits) (r : Bits) : Bits :=
  if h : ∃ i, r∈misses p (g i) then name h.choose else r

theorem Classes.rewrite_at (h : Classes p g) (name : I → Bits) (i : I)
    {r : Bits} (bad : r∈misses p (g i)) : rename p g name r=name i := by
  have ex : ∃ j, r∈misses p (g j) := ⟨i,bad⟩
  rw [rename,dite_eq_left ex]
  exact congrArg name (Classical.byContradiction fun ne =>
    Finset.disjoint_left.mp (h.apart _ _ ne) ex.choose_spec bad)

theorem Classes.relabel (h : Classes p g) {name : I → Bits}
    (chosen : ∀ i, name i∈misses p (g i)) : Relabel p (rename p g name) := by
  intro r w
  rw [rename]
  split
  · next hit =>
    exact ⟨checks.mpr (missed.mp (chosen _)).1,h.equal _ _ hit.choose_spec _ (chosen _)⟩
  exact ⟨w,Semantic.refl p r⟩

theorem Classes.replace (h : Classes p g) (core : Core p T) {name : I → Bits}
    (chosen : ∀ i, name i∈misses p (g i)) :
    let f := rename p g name
    let K := T.image f
    Core p K ∧ K.card=T.card ∧ Selected p g K name ∧
      (∀ r, (∀ i, r∉misses p (g i)) → f r=r) ∧
      ∀ S⊆T, cover p (S.image f)=cover p S := by
  have action := h.relabel chosen
  obtain ⟨next,sz⟩ := action.core core
  have member (i) : name i∈T.image (rename p g name) := by
    obtain ⟨r,m,fail⟩ := excludes core (h.fee i)
    exact Finset.mem_image.mpr ⟨r,m,h.rewrite_at name i fail⟩
  refine ⟨next,sz,⟨?_,?_⟩,?_,?_⟩
  · intro i j same
    exact Classical.byContradiction fun ne =>
      Finset.disjoint_left.mp (h.apart _ _ ne) (chosen i) (same.symm ▸ chosen j)
  · intro i
    ext r
    rw [Finset.mem_inter,Finset.mem_singleton]
    exact ⟨fun m => (h.point next i).unique m ⟨member i,chosen i⟩,
      fun eq => eq.symm ▸ And.intro (member i) (chosen i)⟩
  · intro r away
    exact dite_eq_right (fun ⟨i,v⟩ => away i v)
  intro S sub
  exact Set.ext fun _ => action.replay (fun r m => checks.mpr (core.typed r (sub m)))

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Relabel.core
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.replace
