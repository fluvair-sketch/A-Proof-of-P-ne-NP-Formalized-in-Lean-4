import OwnCubePressCube

/-! At the original eight corners the two orders agree with the
stored plate and, on a satisfiable source, the old diagonal rule
applied to the actual archived codes. The K15 test is unchanged.
The SAT condition is either tested or supplied by a real witness. -/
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

open Weave.OddCube (Corner)
open Bundle (Record Process)
open Port (Board)
open Context
variable {p : Bits} {n E : ℕ} (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot E → Input n) (e : Corner ↪ Slot E)
    {j l : ℕ} {m : Machines} {q : Process m} {A : TM j} {b : Board E}
    (r : Record q A l b) {rule : Rule r.Early}

theorem positive (P : Pairs p n) : (IndexSAT.formula P).encode∈SAT.language := by
  obtain ⟨w,ok,_⟩ := IndexSAT.start P (fun _ => false)
  exact (SAT.mem_language_iff_witness _).mpr ⟨_,ok.1⟩

theorem fixed_entry (inj : Function.Injective f) (d : Bool) :
    realCube s P z f e d true=Plate.original r e ∧
    SecondExchange.total K15Code.f (realCube s P z f e d true)=1 := by
  rw [physical_cube,same_initial P z f e r inj,Plate.before]
  exact ⟨rfl,Fold.initial b e⟩

theorem released_entry (inj : Function.Injective f) (d : Bool)
    (all : Expensive (Select.packet A l) (Shore.page A l).length rule)
    (sat : z∈SAT.language) :
    realCube s P z f e d false=Plate.result r e rule ∧
    SecondExchange.total K15Code.f (realCube s P z f e d false)≠1 := by
  have eq : realCube s P z f e d false=Plate.result r e rule := by
    rw [physical_cube]
    funext i k
    apply Bool.eq_iff_iff.mpr
    rw [free P z f e inj,Plate.reading r e all.1]
    exact iff_of_true (.inr sat) (.inr (all.2.2 _).1)
  exact ⟨eq,by rw [eq];exact (Plate.column r e (i:=Weave.OddCube.origin)
    all.1 (all.2.2 _).1).2⟩

theorem unit_test (inj : Function.Injective f) (d : Bool)
    (all : Expensive (Select.packet A l) (Shore.page A l).length rule) :
    (SecondExchange.total K15Code.f (realCube s P z f e d false)≠1 ↔
      mismatch P z f e) ∧ (mismatch P z f e ↔ twist P z f e) ∧
    (twist P z f e ↔ z∈SAT.language) := by
  obtain ⟨a,c⟩ := crossed_iff P z f e inj
  refine ⟨?_,a.trans c.symm,c⟩
  rw [a]
  refine ⟨fun bad => ?_,fun yes => (released_entry s P z f e r inj d all yes).2⟩
  by_contra no
  have keep : cube P z f e false=cube P z f e true :=
    Classical.byContradiction fun changed => no (c.mp changed)
  have eq : realCube s P z f e d false=realCube s P z f e d true := by
    rw [physical_cube,physical_cube,keep]
  rw [eq] at bad
  exact bad (fixed_entry s P z f e r inj d).2

theorem crossing (inj : Function.Injective f) (d : Bool)
    (all : Expensive (Select.packet A l) (Shore.page A l).length rule) :
    let op := realCube s P z f e d false
    let cl := realCube s P z f e d true
    (op ≠ cl ↔ twist P z f e) ∧
    (SecondExchange.total K15Code.f op ≠ SecondExchange.total K15Code.f cl ↔
      twist P z f e) ∧
    (∀ i k, cl i k=true ↔ i≠k) ∧
    ∀ i k, op i k=true ↔ i≠k ∨ z∈SAT.language := by
  have eq := (unit_test s P z f e r inj d all).1.trans (unit_test s P z f e r inj d all).2.1
  dsimp only
  rw [(fixed_entry s P z f e r inj d).2]
  refine ⟨?_,eq,?_,?_⟩
  · rw [physical_cube,physical_cube];rfl
  · rw [physical_cube];exact pinned P z f e inj
  rw [physical_cube];exact free P z f e inj

theorem sat_forces {F : Bits → Bits} {T : Finset Bits} {v : ℕ}
    {f : Slot (3*v) → Input n} {e : Corner ↪ Slot (3*v)} {a : Fin (4*(3*v)) → Fin n}
    (group : Refund.OnGroup s P F T z f a) (big : 2≤v) :
    (mismatch P z f e ↔ twist P z f e) ∧
    (twist P z f e → Refund.Active s P z f a) ∧
    (∀ d, plane s P z d false f - plane s P z d true f=Refund.changeAtEnd s P z f) ∧
    (twist P z f e → ∀ d,
      Refund.WeaveBack.spent s P f a (4*(3*v))=plane s P z d false f-plane s P z d true f) := by
  obtain ⟨cross,turn⟩ := crossed_iff P z f e group.1.matching.distinct
  have raw (d) : plane s P z d false f-plane s P z d true f=Refund.changeAtEnd s P z f :=
    by rw [before,after];rfl
  refine ⟨cross.trans turn.symm,fun h => Refund.activated group.1 big z (turn.mp h),raw,?_⟩
  intro h d
  rw [raw]
  exact (Refund.WeaveBack.same_loss s P f a group.1 (turn.mp h)).1

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.positive
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.fixed_entry
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.released_entry
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.unit_test
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.crossing
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.sat_forces
