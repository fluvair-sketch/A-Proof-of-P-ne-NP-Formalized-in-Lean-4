import OwnCubeOriginCohort

/-! After k bits of a candidate's actual signed continuation,
choose the least compatible index. At a fixed k the live relation
is a preorder. Its least-index map is idempotent, so the number
of distinct reports is exactly the number of correct predictions. -/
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

open PNP.Replay (Slot Square)
open PNP.Weaving (Supply)
open Pairs (Input)
namespace IndexSAT
variable {p : Bits} {n E k l : ℕ}
    (s : Supply) (P : Pairs p n) (f : Slot E → Input n)

def possible (k : ℕ) (i : Slot E) :=
  Finset.univ.filter (fun j : Slot E =>
    reply s P (f i) ((check (f j)).take k)=true)

theorem mem (k : ℕ) (i j : Slot E) :
    j∈possible s P f k i ↔ Compare k (f i) (f j) := by
  rw [possible,Finset.mem_filter,and_iff_right (Finset.mem_univ _),prefix_answer]

theorem reflexive (k : ℕ) (i : Slot E) : i∈possible s P f k i :=
  (mem s P f k i i).mpr (Compare.self ..)

theorem compose (k : ℕ) {i j z : Slot E}
    (a : j∈possible s P f k i) (b : z∈possible s P f k j) :
    z∈possible s P f k i :=
  (mem s P f ..).mpr (((mem s P f ..).mp a).compose ((mem s P f ..).mp b))

theorem shrinking (le : k≤l) (i : Slot E) : possible s P f l i⊆possible s P f k i :=
  fun j h => (mem s P f k i j).mpr (((mem s P f ..).mp h).earlier le)

def leader (k : ℕ) (i : Slot E) := (possible s P f k i).min' ⟨i,reflexive s P f k i⟩

theorem chosen (k : ℕ) (i : Slot E) : leader s P f k i∈possible s P f k i :=
  Finset.min'_mem _ _

theorem least (k : ℕ) {i j : Slot E} (h : j∈possible s P f k i) :
    leader s P f k i≤j := Finset.min'_le _ _ h

theorem idempotent (k : ℕ) (i : Slot E) :
    leader s P f k (leader s P f k i)=leader s P f k i :=
  le_antisymm (least s P f k (reflexive s P f k _))
    (least s P f k (compose s P f k (chosen s P f k i) (chosen s P f k _)))

def paid (k : ℕ) := Finset.univ.image (leader s P f k)
def fixup (k : ℕ) := Finset.univ \ paid s P f k

theorem fixed (k : ℕ) (i : Slot E) : i∈paid s P f k ↔ leader s P f k i=i := by
  constructor
  · intro m
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp m
    exact idempotent s P f k z
  exact fun eq => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩

theorem growing (le : k≤l) : paid s P f k⊆paid s P f l := by
  intro i m
  have now := (fixed s P f k i).mp m
  apply (fixed s P f l i).mpr
  exact le_antisymm (least s P f _ (reflexive s P f l i))
    (now.symm.trans_le (least s P f _ (shrinking s P f le i (chosen s P f l i))))

theorem accounting (k : ℕ) :
    (fixup s P f k).card+(paid s P f k).card=2^E := by
  rw [fixup,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin]

theorem initial_count : (paid s P f 0).card=1 := by
  let z : Slot E := ⟨0,Nat.two_pow_pos _⟩
  have each (i) : leader s P f 0 i=z := by
    have ready : z∈possible s P f 0 i := by simp [possible,old]
    exact le_antisymm (least _ _ _ _ ready) (show z≤_ from Nat.zero_le _)
  have eq : paid s P f 0={z} := by
    ext i
    rw [fixed,each,Finset.mem_singleton,eq_comm]
  rw [eq,Finset.card_singleton]

theorem end_count (inj : Function.Injective f) : (paid s P f (n+n)).card=2^E := by
  have full : paid s P f (n+n)=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply (fixed s P f _ i).mpr
    have ok := chosen s P f (n+n) i
    rw [possible,Finset.mem_filter,List.take_of_length_le (len _).le,diagonal] at ok
    exact (inj ok.2).symm
  rw [full,Finset.card_univ,Fintype.card_fin]

end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.idempotent
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.growing
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.accounting
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.initial_count
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.end_count
