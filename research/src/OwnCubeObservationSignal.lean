import OwnCubeObservationBridge

/-! Information needed to select an admissible replay. A decoder
can depend on exactly the supplied observation. No efficiency or
input-access restriction is imposed on the underlying machine. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity
open KnotRoundTrip.Next Feedback.Native
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l n : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} {s : Record q A l b} {e : Corner ↪ Slot E} {f : Rule s.Early}
    {T : Finset W} {X Y : Type}

def Decodes (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)
    (test : X → Finset W) (view : X → Y) :=
  ∃ g : Y → Corner → W, ∀ x, g (view x)∈free s e f (test x)

theorem factor (h : Boundary s e f n T) (test : X → Finset W)
    (sub : ∀ x, test x⊆unseen b e T) (view : X → Y) :
    Decodes s e f test view ↔
      ∀ x, ∃ r∈unseen b e T, ∀ z, view z=view x → r∉test z := by
  constructor
  · rintro ⟨g,ok⟩ x
    by_contra! covered
    apply h.no_common
    refine ⟨g (view x),smaller s e f (Finset.empty_subset _) (ok x),fun r hr => ?_⟩
    obtain ⟨z,eq,mem⟩ := covered r hr
    rw [←eq]
    exact smaller s e f (Finset.singleton_subset_iff.mpr mem) (ok z)
  intro missing
  have possible (y : Y) : ∃ L, ∀ x, view x=y → L∈free s e f (test x) := by
    by_cases appears : ∃ x, view x=y
    · obtain ⟨x,rfl⟩ := appears
      obtain ⟨r,mem,all⟩ := missing x
      obtain ⟨L,ok⟩ := (h.possible _ (Finset.erase_subset r (unseen b e T))).mpr
        ⟨r,mem,Finset.notMem_erase _ _⟩
      refine ⟨L,fun z eq => smaller s e f ?_ ok⟩
      intro u hit
      exact Finset.mem_erase.mpr ⟨fun same => all z eq (same ▸ hit),sub z hit⟩
    exact ⟨fun _ => [],fun x eq => (appears ⟨x,eq⟩).elim⟩
  choose g used using possible
  exact ⟨g,fun x => used _ x rfl⟩

def facet (H : Finset W) (x : ↥H) := H.erase x.val

theorem exactly_separate (h : Boundary s e f n T) (view : ↥(unseen b e T) → Y) :
    Decodes s e f (facet (unseen b e T)) view ↔ Function.Injective view := by
  rw [factor h (facet (unseen b e T)) (fun x => Finset.erase_subset x.val _) view]
  constructor
  · intro all x y same
    obtain ⟨r,mem,away⟩ := all y
    have forced (z : ↥(unseen b e T)) (eq : view z=view y) : r=z.val :=
      Classical.byContradiction fun ne => away z eq (Finset.mem_erase.mpr ⟨ne,mem⟩)
    exact Subtype.ext ((forced x same).symm.trans (forced y rfl))
  intro injective x
  refine ⟨x.val,x.property,fun z eq => ?_⟩
  rw [injective eq]
  exact Finset.notMem_erase _ _

theorem bit_bound (h : Boundary s e f n T) (k : ℕ) :
    (∃ view : ↥(unseen b e T) → Fin k → Bool,
      Decodes s e f (facet (unseen b e T)) view) ↔
    (unseen b e T).card≤2^k := by
  have count : Fintype.card ↥(unseen b e T)≤Fintype.card (Fin k → Bool) ↔
      (unseen b e T).card≤2^k := by
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [←count]
  constructor
  · rintro ⟨view,yes⟩
    exact Fintype.card_le_of_injective view ((exactly_separate h view).mp yes)
  intro fit
  obtain ⟨map⟩ := Function.Embedding.nonempty_of_card_le fit
  exact ⟨map,(exactly_separate h map).mpr map.injective⟩

theorem visible_input (h : Boundary s e f n T) :
    Decodes s e f (facet (unseen b e T)) (facet (unseen b e T)) := by
  apply (exactly_separate h _).mpr
  intro x y eq
  apply Subtype.ext
  by_contra ne
  have yes : x.val∈facet (unseen b e T) y := Finset.mem_erase.mpr ⟨ne,x.property⟩
  rw [←eq] at yes
  exact Finset.notMem_erase _ _ yes

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.factor
#print axioms CoastlineQ.Own.Cube.Observation.exactly_separate
#print axioms CoastlineQ.Own.Cube.Observation.bit_bound
#print axioms CoastlineQ.Own.Cube.Observation.visible_input
