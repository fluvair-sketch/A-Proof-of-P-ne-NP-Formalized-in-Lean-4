import OwnCubePublic

/-! On one and the same self-page the public question uses the
existence of a rejection. The board indexed by returned rows uses
a passing bit. Recover the complete public block and compare the
two selected semantic coordinates, with the exact same index. -/
namespace CoastlineQ.Own.Cube.Fold
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open PNP.Replay
open Port FinalWeave.Cube FinalWeave.Kernel
open Weave.OddCube Weave.Cauchy
open BarrierRoundTrip.ThreeBarriers
open scoped Classical
noncomputable section

variable {E r h : ℕ} (b : Board E) (e : Corner ↪ Slot E) (k : Corner)
  {R : W → W} {y : W} {q : Polynomial ℕ}

theorem canonical : stored b e=pass id := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [old,pass,bne_iff_ne];rfl

theorem detector (audit : Crossing.contest R) :
    Public.hole b.page b.base ↔ ¬demand b.page b.base (defend R b.page b.base) := by
  rw [Public.hole,and_iff_right b.valid]
  constructor
  · exact fun miss => ((audit _ b.valid _).mp miss).2
  intro rejected good
  apply rejected
  by_cases right : (defend R b.page b.base).length=Shore.width b.page
  · exact good _ right
  obtain ⟨_,a⟩ := Shore.contract
  exact a.off _ _ _ b.valid right

theorem hole_of_middle (side : Middle b y) : Public.hole b.page b.base :=
  fun g => (side.extra.2.2 y side.extra.2.1).mpr rfl (g.2 _ side.extra.2.1)

theorem extracted (side : Middle b y) (contract : Coast.Contract Shore.dom Shore.body Shore.width q) :
    Public.matrix k q b.page b.base=frozen b e k := by
  rw [Public.form k contract,ite_eq_left (hole_of_middle b side),
    toggle_one b e k side.base,canonical]

theorem stamp (contract : Coast.Contract Shore.dom Shore.body Shore.width q) :
    Public.matrix k q b.page b.base k k=true ↔ Public.hole b.page b.base := by
  rw [Public.form k contract]
  by_cases h : Public.hole b.page b.base <;>
    simp [h,overlay,pulse,pass,bitXor]

theorem returned :
    output b e k (defend R b.page) k k=true ↔ demand b.page b.base (defend R b.page b.base) := by
  rw [output,replace,ite_eq_left rfl,decide_eq_true_iff]

theorem opposite_entry (audit : Crossing.contest R)
    (contract : Coast.Contract Shore.dom Shore.body Shore.width q) :
    Public.matrix k q b.page b.base k k = !(output b e k (defend R b.page) k k) := by
  apply Bool.eq_iff_iff.mpr
  rw [stamp b k contract,detector b audit,←returned b e k (R:=R)]
  cases output b e k (defend R b.page) k k <;> decide

theorem difference (side : Middle b y) (audit : Crossing.contest R)
    (contract : Coast.Contract Shore.dom Shore.body Shore.width q) :
    Public.matrix k q b.page b.base = overlay (output b e k (defend R b.page)) (pulse (k,k)) ∧
    SecondExchange.total K15Code.f (Public.matrix k q b.page b.base)≠1 ∧
    SecondExchange.total K15Code.f (output b e k (defend R b.page))=1 := by
  rw [extracted b e k side contract,fresh b e k side audit]
  exact ⟨toggle_one b e k side.base,loses b e k side.base,initial b e⟩

theorem no_transfer (audit : Crossing.contest R)
    (contract : Coast.Contract Shore.dom Shore.body Shore.width q) :
    Public.matrix k q b.page b.base≠output b e k (defend R b.page) := by
  intro eq
  have h := opposite_entry b e k audit contract
  rw [eq] at h
  exact (by decide : ∀ a : Bool, a≠(!a)) _ h

theorem accepted_iff (center : Center b)
    (contract : Coast.Contract Shore.dom Shore.body Shore.width q) :
    SecondExchange.total K15Code.f (Public.matrix k q b.page b.base)=1 ↔
      Coast.Eligible Shore.dom Shore.body Shore.width b.page b.base :=
  Public.eligible k contract _ _ center.short

end
end CoastlineQ.Own.Cube.Fold
#print axioms CoastlineQ.Own.Cube.Fold.extracted
#print axioms CoastlineQ.Own.Cube.Fold.opposite_entry
#print axioms CoastlineQ.Own.Cube.Fold.difference
#print axioms CoastlineQ.Own.Cube.Fold.no_transfer
