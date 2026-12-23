import FWWeftEnd

/-! Count maximal feasible collections of outside requests, not raw words
    or maximal codes with multiplicity. These collections capture precisely
    the number of mutually incompatible requests preserving a fixed past. -/
namespace FinalWeave.Loop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open WeftOutside (outside fits fork common)
open scoped Classical
noncomputable section
variable {p z c : Bits} {F H R : Bits → Bits} {t E n q : ℕ} {T D : Finset Bits} {A : List Bits}

def ask (p : Bits) (A : List Bits) (T D : Finset Bits) :=
  (∀ j∈D, outside p T j) ∧ ∃ c, fits p A D c

def peak (p : Bits) (A : List Bits) (T D : Finset Bits) :=
  ask p A T D ∧ ∀ B, ask p A T B → D ⊆ B → B ⊆ D

private theorem finite (p : Bits) (A : List Bits) (T : Finset Bits) :
    ∃ L : Finset (Finset Bits), ∀ D, D∈L ↔ ask p A T D := by
  obtain ⟨U,m⟩ := FinalWeave.Cube.pool (Shore.width p)
  refine ⟨U.powerset.filter (ask p A T),fun D => ?_⟩
  rw [Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨fun j hj => (m j).mpr (h.1 j hj).1,h⟩⟩

def peaks (p : Bits) (A : List Bits) (T : Finset Bits) :=
  (finite p A T).choose.filter (peak p A T)

theorem at_peak : D∈peaks p A T ↔ peak p A T D := by
  rw [peaks,Finset.mem_filter,(finite p A T).choose_spec]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem extend (feas : ask p A T D) :
    ∃ B∈peaks p A T, D ⊆ B := by
  obtain ⟨L,h⟩ := finite p A T
  obtain ⟨B,m,top⟩ := Finset.exists_max_image (L.filter (D ⊆ ·)) Finset.card
    ⟨D,Finset.mem_filter.mpr ⟨(h _).mpr feas, Finset.Subset.refl _⟩⟩
  obtain ⟨live,inc⟩ := Finset.mem_filter.mp m
  refine ⟨B,at_peak.mpr ⟨(h B).mp live,fun V good sub => ?_⟩,inc⟩
  have same := Finset.eq_of_subset_of_card_le sub
    (top V (Finset.mem_filter.mpr ⟨(h V).mpr good,inc.trans sub⟩))
  exact same.symm.subset

theorem meet {B : Finset Bits} (a : D∈peaks p A T) (b : B∈peaks p A T)
    (x : fits p A D c) (y : fits p A B c) : D=B := by
  have da := at_peak.mp a
  have db := at_peak.mp b
  have all : ask p A T (D∪B) :=
    ⟨fun j h => (Finset.mem_union.mp h).elim (da.1.1 j) (db.1.1 j),
      c,x.1,fun j h => (Finset.mem_union.mp h).elim (x.2 j) (y.2 j)⟩
  exact Finset.Subset.antisymm (Finset.Subset.trans Finset.subset_union_left
    (db.2 _ all Finset.subset_union_right))
    (Finset.Subset.trans Finset.subset_union_right (da.2 _ all Finset.subset_union_left))

theorem count_iff {ι : Type} [Fintype ι] :
    Fintype.card ι ≤ (peaks p A T).card ↔
    ∃ B : ι → Finset Bits, (∀ i, ask p A T (B i)) ∧
      ∀ i j c, fits p A (B i) c → fits p A (B j) c → i=j := by
  constructor
  · intro le
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ι≤Fintype.card ↥(peaks p A T) by simpa using le)
    exact ⟨fun i => (f i).val,fun i => (at_peak.mp (f i).property).1,fun i j _ x y =>
      f.injective (Subtype.ext (meet (f i).property (f j).property x y))⟩
  rintro ⟨B,ok,apart⟩
  choose V mem inc using fun i => extend (ok i)
  let f : ι → ↥(peaks p A T) := fun i => ⟨V i,mem i⟩
  have inj : Function.Injective f := by
    intro i j same
    have eq : V i=V j := congrArg Subtype.val same
    obtain ⟨c,h,yes⟩ := (at_peak.mp (mem j)).1.2
    exact apart i j c ⟨h,fun r hr => yes _ (eq ▸ inc i hr)⟩
      ⟨h,fun r hr => yes _ (inc j hr)⟩
  simpa using Fintype.card_le_of_injective f inj

theorem one (a : Trail.Final F H p (t+1) T) :
    let L := (log F H p t).tests
    (peaks p L T).card=1 ↔ ¬fork p L T := by
  intro L
  obtain ⟨c,top,keep,_⟩ := LastStep.no_escape a
  have equivalence := (WeftOutside.exact a top keep).1
  have base : ask p L T ∅ := ⟨by simp, c,keep,by simp⟩
  obtain ⟨B,h,_⟩ := extend base
  constructor
  · intro card split
    have is : peaks p L T={B} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr h) (by rw [card,Finset.card_singleton])).symm
    obtain ⟨d,good⟩ := (at_peak.mp h).1.2
    apply (equivalence.mp split)
    refine ⟨d,good.1,fun r out ok => good.2 _ ?_⟩
    obtain ⟨z,k,v⟩ := ok
    have yes : ask p L T {r} := ⟨by simpa using out,z,k,by simpa using v⟩
    obtain ⟨V,m,sub⟩ := extend yes
    rw [is,Finset.mem_singleton] at m
    exact (Finset.singleton_subset_iff.mp (m ▸ sub))
  intro no
  have all : common p L T := Classical.byContradiction (fun h => no (equivalence.mpr h))
  obtain ⟨d,agree,works⟩ := all
  have shared (V) (v : V∈peaks p L T) : fits p L V d := by
    obtain ⟨legal,y,k,pass⟩ := (at_peak.mp v).1
    exact ⟨agree,fun r hr => works _ (legal r hr) ⟨y,k,pass _ hr⟩⟩
  have is : peaks p L T={B} := Finset.Subset.antisymm
    (fun V v => Finset.mem_singleton.mpr (meet v h (shared V v) (shared B h)))
    (Finset.singleton_subset_iff.mpr h)
  rw [is,Finset.card_singleton]

end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.extend
#print axioms FinalWeave.Loop.meet
#print axioms FinalWeave.Loop.count_iff
#print axioms FinalWeave.Loop.one
