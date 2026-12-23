import OwnCubePressBill

/-! An exact collision count and an original first-bill minimum
on the same time slices. At full early capacity the first single
release is possible, but zero discrepancies are possible too.
With one less bit the required set is much larger than a singleton. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared
open PNP.Transfer (Reader)
open _root_.Weave.Anchored (Rows Accepts)
open _root_.Weave.OddCube (Corner)
open Binary (code BlindAt)
open Bundle (Process Record)
open Port (Board)
local notation "ori" => Weave.OddCube.origin
variable {u j l n b : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B) (s : Supply)
    {p z : Bits} {P : Pairs p n} {f : Slot (3*u) → Input n}
    {e : Corner ↪ Slot (3*u)}

theorem correct_tags (blind : BlindAt u) {w : Reader}
    (correct : Scan.Four w) (b : ℕ) :
    Tags w (3*u) b ↔ 3*u≤b := by
  constructor
  · rintro ⟨tag,keep⟩
    have inject : Function.Injective tag := by
      intro i j eq
      by_contra ne
      have same := keep i j i eq (congrFun (blind i j) i)
      obtain ⟨yes,no,_⟩ := after_cut ne w correct
      exact Bool.false_ne_true (no.symm.trans (same.symm.trans yes))
    have le := Fintype.card_le_of_injective _ inject
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at le
    exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp le
  intro le
  have small : Fintype.card (Input (3*u))≤Fintype.card (Input b) := by
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) le
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le small
  exact ⟨tag,by intro i j t eq _;rw [tag.injective eq]⟩

theorem full_tags (blind : BlindAt u) (L : Layout) (b : ℕ) :
    (Tags s.reader (3*u) b ↔ 3*u≤b) ∧ slots (3*u) s.reader s.reader=∅ ∧
    (Realized L s.middle b (opened r (r.clock r.last+1)) ↔ 3*u≤b) ∧
    (Realized (E:=3*u) L s.middle b ∅ ↔ 3*u≤b) ∧
    (∀ a v, slots (3*u) a v = opened r (r.clock r.last+1) → a≠v) := by
  have first := start_iff r blind s.legal L b
  have zero (w : Reader) : slots (3*u) w w=∅ := by ext i;simp [slots_iff]
  have full : Scan.Four s.reader := fun _ _ _ _ _ => s.correct _ _
  refine ⟨correct_tags blind full _,zero _,first.2.1,?_,?_⟩
  · rw [←(times r).1]
    exact first.1
  rintro a v eq rfl
  rw [zero,(times r).2.1] at eq
  exact Finset.singleton_ne_empty _ eq.symm

def PricePoint (P : Pairs p n) (f : Slot (3*u) → Input n)
    (e : Corner ↪ Slot (3*u)) (z : Bits) :=
  let t := r.clock r.last
  (∀ dir, SecondExchange.total K15Code.f (sectionCube s P z f (opened r (t+2)) dir e)=1 ∧
      SecondExchange.total K15Code.f (sectionCube s P z f (opened r (t+1)) dir e)≠1) ∧
  slots (3*u) s.reader s.reader=∅ ∧
  ∀ L : Layout, ∀ b,
    (Tags s.reader (3*u) b ↔ 3*u≤b) ∧
    (Realized L s.middle b (opened r (t+1)) ↔ 3*u≤b) ∧
    (Realized (E:=3*u) L s.middle b ∅ ↔ 3*u≤b) ∧
    (b<3*u → ∀ t, Realized L s.middle b (opened r t) → 2^(3*u-1)+1≤(opened r t).card) ∧
    ∀ dir k, 4*(3*u)≤k →
      IsLeast (Amounts r dir L s.middle b s P z f k) (k*lowerCost (3*u) b)

theorem meeting (blind : BlindAt u) (pos : 0<u) (latest : e ori=r.last)
    (inj : Function.Injective f) (sat : z∈SAT.language) (P : Pairs p n) :
    PricePoint r s P f e z := by
  obtain ⟨L⟩ := available
  refine ⟨fun dir => ?_,(full_tags r s blind L 0).2.1,fun l b => ?_⟩
  · have read := detected (s:=s) (P:=P) r dir latest inj sat
    exact ⟨(read _).mpr (times r).1,mt (read _).mp (by rw [(times r).2.1];simp)⟩
  obtain ⟨a,_,c,d,_⟩ := full_tags r s blind l b
  exact ⟨a,c,d,half_plus r pos blind s.legal l b,fun dir _ bits =>
    (minimum_paid (s:=s) r dir blind s.legal l pos bits latest sat P inj b).1⟩
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.correct_tags
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.full_tags
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.meeting
