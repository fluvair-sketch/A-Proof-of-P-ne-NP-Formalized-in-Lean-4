import FWAfterTypes

/-! A response to a committed change. Choose a repaired row only after
    seeing the replacement. Restore as many old successes as possible
    while retaining that row, then expose an actual original loss. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

def lost (p c d j : Bits) :=
  j.length=Shore.width p ∧ demand p c j ∧ ¬demand p d j

def move (p c d r : Bits) := d.length≤p.length^3 ∧ lost p d c r

theorem exists_best (c : Bits) (fee : d.length≤p.length^3) (gain : demand p d r) :
    ∃ e, best p c r e ∧ shared p c d e := by
  obtain ⟨U,m⟩ := FinalWeave.Cube.pool (Shore.width p)
  let keep (x : Bits) := U.filter fun j => demand p c j ∧ demand p x j
  have rel (x y : Bits) : keep x ⊆ keep y ↔ shared p c x y := by
    constructor
    · intro inc j len old yes
      exact (Finset.mem_filter.mp (inc (Finset.mem_filter.mpr ⟨(m j).mpr len,old,yes⟩))).2.2
    intro law j hj
    obtain ⟨a,b,h⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨a,b,law j ((m j).mp a) b h⟩
  let menu := U.powerset.filter (fun S => keep d ⊆ S ∧
    ∃ x : Bits, x.length≤p.length^3 ∧ demand p x r ∧ keep x=S)
  have legal (x : Bits) (price : x.length≤p.length^3) (yes : demand p x r)
      (inc : keep d ⊆ keep x) : keep x∈menu := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),inc,x,price,yes,rfl⟩
  obtain ⟨S,mS,top⟩ := Finset.exists_max_image menu Finset.card
    ⟨_,legal d fee gain (Finset.Subset.refl _)⟩
  obtain ⟨inc,e,short,ok,rfl⟩ := (Finset.mem_filter.mp mS).2
  refine ⟨e,⟨short,ok,fun x price pass step => ?_⟩,(rel d e).mp inc⟩
  have sub := (rel e x).mpr step
  have eq := Finset.eq_of_subset_of_card_le sub (top _ (legal x price pass (inc.trans sub)))
  exact (rel x e).mp eq.symm.subset

theorem must_lose (top : LastStep.maximal p c) (step : move p c d r) :
    ¬LoopMax.preserves p c d :=
  fun inc => step.2.2.2 (top.2 d step.1 inc _ step.2.1 step.2.2.1)

theorem original (stay : shared p c d e) (h : lost p c e j) : lost p c d j :=
  ⟨h.1,h.2.1,fun ok => h.2.2 (stay j h.1 h.2.1 ok)⟩

theorem indivisible (top : best p c r e) (miss : lost p c e j)
    (u : Bits) (fee : u.length≤p.length^3) (both : shared p c e u) :
    ¬(demand p u r ∧ demand p u j) :=
  fun h => miss.2.2 (top.2.2 u fee h.1 both j miss.1 miss.2.1 h.2)

theorem iff_pinned (fee : e.length≤p.length^3) (yes : demand p e r) :
    best p c r e ↔ ∀ j, lost p c e j →
      ∀ u : Bits, u.length≤p.length^3 → shared p c e u → ¬(demand p u r ∧ demand p u j) := by
  refine ⟨fun top _ miss => indivisible top miss,fun test => ⟨fee,yes,?_⟩⟩
  intro u size gain common j width old patch
  by_contra no
  exact test j ⟨width,old,no⟩ u size common ⟨gain,patch⟩

def opposed (p c e r j : Bits) (U : Finset Bits) :=
  FinalWeave.Cube.Core p U ∧ Alone p U c r ∧ Alone p U e j ∧
    ∀ k∈U, k≠r → k≠j → demand p c k ∧ demand p e k

theorem common_core (price : c.length≤p.length^3) (row : r.length=Shore.width p)
    (old : ¬demand p c r) (top : best p c r e) (loss : lost p c e j) :
    ∃ U, opposed p c e r j U := by
  obtain ⟨U,m⟩ := FinalWeave.Cube.pool (Shore.width p)
  let K := U.filter (fun k => demand p c k ∧ demand p e k)
  let Q := insert r (insert j K)
  have typeQ : ∀ k∈Q, k.length=Shore.width p := by
    intro k h
    rcases Finset.mem_insert.mp h with eq|h
    · exact eq.symm ▸ row
    rcases Finset.mem_insert.mp h with eq|h
    · exact eq.symm ▸ loss.1
    exact (m _).mp (Finset.mem_filter.mp h).1
  have no : ¬FinalWeave.Cube.fits p Q := by
    rintro ⟨u,fee,all⟩
    have pass (k) (h : k∈Q) := all k (Finset.mem_toList.mpr h)
    have common : shared p c e u := fun k w l a =>
      pass k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨(m _).mpr w,l,a⟩)))
    exact indivisible top loss u fee common
      ⟨pass _ (Finset.mem_insert_self ..),pass _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩
  obtain ⟨L,sub,core⟩ := Cube.inside_core typeQ no
  have left (k) (hk : k∈L) : ¬demand p c k ↔ k=r := by
    refine ⟨fun bad => ?_,fun h => h.symm ▸ old⟩
    rcases Finset.mem_insert.mp (sub hk) with eq|h
    · exact eq
    rcases Finset.mem_insert.mp h with eq|h
    · exact (bad (eq.symm ▸ loss.2.1)).elim
    exact (bad (Finset.mem_filter.mp h).2.1).elim
  have right (k) (hk : k∈L) : ¬demand p e k ↔ k=j := by
    refine ⟨fun bad => ?_,fun h => h.symm ▸ loss.2.2⟩
    rcases Finset.mem_insert.mp (sub hk) with eq|h
    · exact (bad (eq.symm ▸ top.2.1)).elim
    rcases Finset.mem_insert.mp h with eq|h
    · exact eq
    exact (bad (Finset.mem_filter.mp h).2.2).elim
  have atL (x y : Bits) (fee : x.length≤p.length^3)
      (only : ∀ k∈L, ¬demand p x k ↔ k=y) : y∈L := by
    by_contra out
    refine core.whole ⟨x,fee,fun k h => ?_⟩
    have hit := Finset.mem_toList.mp h
    exact Classical.byContradiction fun bad => out (((only _ hit).mp bad) ▸ hit)
  exact ⟨L,core,⟨atL c r price left,price,left⟩,⟨atL e j top.1 right,top.1,right⟩,
    fun k h a b => ⟨Classical.byContradiction fun bad => a ((left k h).mp bad),
      Classical.byContradiction fun bad => b ((right k h).mp bad)⟩⟩

/-- If one lost check is compulsory, it is the entire loss set. -/
theorem solo (valid : p∈Shore.dom) (no : p∉Shore.Q) (old : ¬demand p c r)
    (top : best p c r e) (miss : lost p c e j) (must : j∈Cube.forcedSet p) :
    ∀ k, lost p c e k → k=j := by
  obtain ⟨u,h⟩ := (Cube.mandatory_iff valid no).mp (Cube.member.mp must)
  have on : demand p u r := (h.pass valid r).mpr (fun eq => old (eq.symm ▸ miss.2.1))
  have keep : shared p c e u := fun i _ _ yes =>
    (h.pass valid i).mpr (fun eq => miss.2.2 (eq ▸ yes))
  intro k hk
  by_contra ne
  exact indivisible top hk u h.1 keep ⟨on,(h.pass valid k).mpr ne⟩

end
end FinalWeave.After
#print axioms FinalWeave.After.exists_best
#print axioms FinalWeave.After.indivisible
#print axioms FinalWeave.After.iff_pinned
#print axioms FinalWeave.After.common_core
#print axioms FinalWeave.After.solo
