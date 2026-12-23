import OwnCubeCross

/-! The checks common to *all* minimal obstructions have an exact
description by tests of circuits. This result does not require the
algorithm to be given a list of the minimal obstructions. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.CircuitCode
open PNP.Replay
open KnotRoundTrip.Next Feedback.Native
open Port FinalWeave.Cube
open scoped Classical
noncomputable section

variable {E : ℕ} {p y c : W} {T U : Finset W} (b : Board E)

def Fault (p c y : W) :=
  c.length≤p.length^3 ∧ y.length=Shore.width p ∧ ∀ z : W, z.length=Shore.width p →
    (¬demand p c z ↔ z=y)

def Common (p y : W) := y.length=Shore.width p ∧ ∀ T, Core p T → y∈T

theorem compulsory (f : Fault p c y) : Common p y := by
  refine ⟨f.2.1,fun S core => ?_⟩
  by_contra missing
  apply core.whole
  refine ⟨c,f.1,fun z m => ?_⟩
  have hit := Finset.mem_toList.mp m
  by_contra bad
  exact missing (((f.2.2 z (core.typed z hit)).mp bad) ▸ hit)

theorem inside_core (typed : ∀ z∈U, z.length=Shore.width p) (no : ¬fits p U) :
    ∃ T, T⊆U ∧ Core p T := by
  let D := U.powerset.filter fun S => ¬fits p S
  have inhabited : D.Nonempty :=
    ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,no⟩⟩
  obtain ⟨S,h,least⟩ := Finset.exists_min_image D Finset.card inhabited
  obtain ⟨sub,bad⟩ := Finset.mem_filter.mp h
  have inc := Finset.mem_powerset.mp sub
  refine ⟨S,inc,⟨fun z m => typed _ (inc m),bad,fun L small => ?_⟩⟩
  by_contra failed
  exact (Finset.card_lt_card small).not_ge (least L
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (small.1.trans inc),failed⟩))

theorem mandatory_iff (valid : p∈Shore.dom) (negative : p∉Shore.Q) :
    Common p y ↔ ∃ c, Fault p c y := by
  refine ⟨fun all => ?_,fun ⟨_,f⟩ => compulsory f⟩
  obtain ⟨V,typed⟩ := pool (Shore.width p)
  have yes : fits p (V.erase y) := by
    by_contra no
    obtain ⟨S,m,c⟩ := inside_core (fun z h => (typed z).mp (Finset.mem_erase.mp h).2) no
    exact Finset.notMem_erase y V (m (all.2 S c))
  obtain ⟨w,fee,good⟩ := yes
  have hold (z) (width : z.length=Shore.width p) (diff : z≠y) : demand p w z :=
    good z (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨diff,(typed z).mpr width⟩))
  have bad : ¬demand p w y := by
    intro ok
    apply negative
    refine (Shore.original _).mpr ⟨valid,w,fee,fun z h => ?_⟩
    by_cases same : z=y
    · exact same.symm ▸ ok
    exact hold z h same
  exact ⟨w,fee,all.1,fun z h => ⟨fun miss => Classical.byContradiction fun e => miss (hold z h e),
    fun eq test => bad (eq ▸ test)⟩⟩

theorem forced_answer {R : W → W} (valid : p∈Shore.dom) (audit : Crossing.contest R)
    (f : Fault p c y) : defend R p c=y := by
  have failed : ¬Coast.Good Shore.body Shore.width p c :=
    fun ok => (f.2.2 y f.2.1).mpr rfl (ok y f.2.1)
  have issue := (audit p valid c).mp failed
  exact (f.2.2 _ issue.1).mp issue.2

theorem main_row (i : Slot E) : Fault b.page (b.codes i).encode (b.row i) :=
  ⟨b.short i,b.width i,fun y _ => by rw [cell b i];simp⟩

structure Middle (b : Board E) (y : W) : Prop where
  base : Center b
  extra : Fault b.page b.base y
  outside : ∀ i, b.row i≠y

theorem count_more (side : Middle b y) (core : Core b.page T) :
    2^E+1≤T.card := by
  let S := Finset.univ.image b.row
  have fresh : y∉S := by
    intro member
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
    exact side.outside _ same
  have inc : insert y S⊆T := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|h
    · exact (compulsory side.extra).2 _ core
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact inside b core i
  have bound := Finset.card_le_card inc
  rw [Finset.card_insert_of_notMem fresh] at bound
  simpa only [S,Finset.card_image_of_injective _ b.distinct,Slot,Finset.card_univ,
    Fintype.card_fin] using bound

theorem core_hit {R : W → W} (side : Middle b y) (audit : Crossing.contest R) (core : Core b.page T) :
    defend R b.page b.base=y ∧ y∈T ∧ ∀ i, defend R b.page (b.codes i).encode=b.row i ∧ b.row i∈T :=
  ⟨forced_answer b.valid audit side.extra,(compulsory side.extra).2 _ core,
    fun i => ⟨b.forced audit i,inside b core i⟩⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.mandatory_iff
#print axioms CoastlineQ.Own.Cube.count_more
#print axioms CoastlineQ.Own.Cube.core_hit
