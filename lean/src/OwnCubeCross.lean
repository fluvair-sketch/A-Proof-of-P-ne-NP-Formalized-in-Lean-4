import OwnCubeBound

/-! At the old capacity equality the entire retained set must
consist of board rows. Hence a center passing the board also
survives. The collision would supply a single original witness
for all rows, not a new repair chosen for each face. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.CircuitCode
open PNP.Replay
open KnotRoundTrip.Next
open Feedback.Native
open Port
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {E r h : ℕ} (b : Board E) {R : W → W}

structure Center (b : Board E) : Prop where
  short : b.base.length≤b.page.length^3
  formed : ∃ C : RawCircuit, C.WellFormed (Coast.Native.width (2*b.page.length+3)) ∧ C.encode=b.base
  pass : ∀ i, demand b.page b.base (b.row i)

def used (b : Board E) (S : Finset W) :=
  Finset.univ.filter (fun i => b.row i∈S)

theorem partition (S : Finset W) :
    (used b S).card+(live b S).card=2^E := by
  simpa only [used,live,Slot,Finset.card_univ,Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i : Slot E => b.row i∈S)

theorem accounted (S : Finset W) (full : S.card+(live b S).card≤2^E) :
    S=(used b S).image b.row := by
  have sub : (used b S).image b.row⊆S := by
    intro y m
    obtain ⟨i,x,rfl⟩ := Finset.mem_image.mp m
    exact (Finset.mem_filter.mp x).2
  symm
  apply Finset.eq_of_subset_of_card_le sub
  rw [Finset.card_image_of_injective _ b.distinct]
  have all := partition b S
  omega

theorem intact (center : Center b) (S : Finset W)
    (full : S.card+(live b S).card≤2^E) : agrees b.page b.base S.toList := by
  refine ⟨center.short,fun r member => ?_⟩
  have hit := Finset.mem_toList.mp member
  rw [accounted b S full] at hit
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
  exact center.pass _

def Represents (b : Board E) (S : Finset W) (R : W → W) (p : Dialogue Bool r h) :=
  ∀ c, agrees b.page c S.toList → p.call c=defend R b.page c

theorem on_board (S : Finset W) (p : Dialogue Bool r h) (audit : Crossing.contest R)
    (same : Represents b S R p) : Fits b (live b S) p := by
  intro i l
  have a := (layer b S.toList i).mpr (by rw [Finset.toList_toFinset];exact l)
  exact (same _ a).trans (b.forced audit i)

theorem collision (center : Center b) (S : Finset W) (p : Dialogue Bool r h)
    (audit : Crossing.contest R) (same : Represents b S R p)
    (budget : S.card+2^h*(r+1)≤2^E) :
    agrees b.page b.base S.toList ∧
      ∃ i∈live b S, p.call b.base=b.row i ∧
        defend R b.page b.base=defend R b.page (b.codes i).encode ∧
        demand b.page b.base (defend R b.page b.base) := by
  have ok := on_board b S p audit same
  have bound := room b (live b S) p ok
  have old := count b S
  have retained := intact b center S (by omega)
  obtain ⟨i,hit,eq⟩ := hits b (live b S) p ok (by omega)
  have base : defend R b.page b.base=b.row i := (same _ retained).symm.trans eq
  exact ⟨retained,i,hit,eq,base.trans (b.forced audit i).symm,base.symm ▸ center.pass i⟩

theorem witness (center : Center b) (S : Finset W) (p : Dialogue Bool r h)
    (audit : Crossing.contest R) (same : Represents b S R p)
    (budget : S.card+2^h*(r+1)≤2^E) :
    Coast.Eligible Shore.dom Shore.body Shore.width b.page b.base ∧ b.page∈Shore.Q := by
  obtain ⟨_,_,_,_,_,pass⟩ := collision b center S p audit same budget
  have good : Coast.Good Shore.body Shore.width b.page b.base := by
    by_contra bad
    exact ((audit _ b.valid _).mp bad).2 pass
  exact ⟨⟨b.valid,center.short,good⟩,(Shore.original _).mpr ⟨b.valid,_,center.short,good⟩⟩

theorem strict (center : Center b) (no : b.page∉Shore.Q) (S : Finset W)
    (p : Dialogue Bool r h) (audit : Crossing.contest R) (same : Represents b S R p) :
    2^E<S.card+2^h*(r+1) :=
  lt_of_not_ge (fun cap => no (witness b center S p audit same cap).2)

theorem core_strict (center : Center b) {T : Finset W} (core : Core b.page T)
    (S : Finset W) (p : Dialogue Bool r h) (audit : Crossing.contest R)
    (same : Represents b S R p) : 2^E<S.card+2^h*(r+1) := by
  by_contra! low
  obtain ⟨⟨_,fee,all⟩,_⟩ := witness b center S p audit same low
  exact core.whole ⟨b.base,fee,fun a h => all _ (core.typed a (Finset.mem_toList.mp h))⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.collision
#print axioms CoastlineQ.Own.Cube.witness
#print axioms CoastlineQ.Own.Cube.core_strict
