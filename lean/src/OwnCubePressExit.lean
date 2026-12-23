import OwnCubePressFourJoint

/-! End-to-end comparison after reinstating compression. The two
public printers and comparison logic precede the choice of source
or scale. Reading the hard four-control predicate is the only step
of the new comparison here that uses the global hypothesis. -/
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
open Port (Board Dialogue)
open _root_.CoastlineQ.Own.Cube.Observation (visible)
local notation "ori" => Weave.OddCube.origin

theorem incoming :
    ∃ reader : PNP.Transfer.Reader, Handles reader ∧ Shared.Four.pack∈FP ∧
      Fourth.middle∈FP ∧ (∀ x, Elevator.Middle.asks (Fourth.middle x)) ∧
      (∀ dir g, Shared.Four.output dir∈FP ∧ Shared.Four.ticket reader dir g∈FP) ∧
      (∀ dir, NPComplete {v | Live (Shared.Four.output dir v) (Shared.Four.label false true)}) ∧
      ∀ (p : Bits) n (P : Pairs p n) (z : Bits) dir (x y : Input n),
        Shared.Four.permission reader dir (Shared.Four.package P z) (queryWord P x y)=
          fibre (middle P z) (queryWord P x y) := by
  obtain ⟨reader,legal,_⟩ := IndexSAT.simple
  exact ⟨reader,legal,Shared.Four.print_all,Fourth.first_fp,Fourth.asked,
    fun dir g => ⟨(Shared.Four.printed dir).1,Shared.Four.uniform reader dir g⟩,
    Shared.Four.hard,fun _ _ P z dir x y => Shared.Four.actual P z legal dir x y⟩

set_option maxHeartbeats 3400000 in
theorem after_press (a : Supply) {reader : PNP.Transfer.Reader} (handle : Handles reader) :
    (∀ dir lock, FPPred (fun w => Shared.Four.read a reader dir lock w=true)) ∧
    ∃ (R : Bits → Bits), R∈FP ∧ SourceTest R ∧ Public a ∧
    ∃ (D : Bits → Bits) (ρ : Polynomial ℕ), D∈FP ∧ Shared.Second D ∧ Saturation.Drop.Contract ρ ∧
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ Orbit.controller m∈FP ∧ 0<K ∧ 0<C ∧ 2<N ∧
      ∀ U, ∃ u≥U, 22≤u ∧ Shared.Binary.BlindAt u ∧ Shared.Binary.Outcome N u ∧
        (∀ b, (Shared.Binary.After (3*u) b ↔ 1≤b) ∧
          (Shared.Binary.Before (3*u) b ↔ 3*u≤b)) ∧
      ∃ (x : Qualified m.A) (board : Board (3*u)) (y : Bits) (h : ℕ)
        (T : Finset Bits) (r : Record q m.A x.val board) (e : Corner ↪ Slot (3*u))
        (d : Dialogue Bool (2^(3*u)-1) 0),
        Plate.Aligned a m q G K u x board y h T r e d ∧ Integrated m q G C u x board h T r e ∧
        let p := Shore.page m.A x.val
        let z := R (pair p (r.code r.last).encode)
        ∃ (P : Pairs p (dimension p)) (f : Slot (3*u) → Input (dimension p))
          (b : Fin (4*(3*u)) → Fin (dimension p)),
          Agreement m p T (visible board e) C P ∧
          (fun v => middle P (R v))∈FP ∧ Refund.OnGroup a P m.D.fn T z f b ∧
          Sorted r f ∧ Coupled (x:=x) a G R r P e f b ∧
          Orbit.SameTime a m p (board.row (e ori)) y (r.code r.last).encode board.base T P f e z ∧
          (∀ bit, ∃ code, Orbit.Works p T (board.row (e ori)) y bit code) ∧
          (¬∃ code, ∀ bit, Orbit.Works p T (board.row (e ori)) y bit code) ∧
          Boundaries m.A x.val ρ a R D P f e ∧ Contrast (m:=m) a x ρ D P f b e ∧
          Shared.PricePoint r a P f e z ∧
          (fun v => Shared.Four.package P (R v))∈FP ∧
          (∀ dir, Shared.Four.Audited a dir reader P f e r z) ∧
          ∀ dir, Turning (x:=x) a r e y z P f dir ∧ Settlement (x:=x) a r P f z dir ∧
            let H := fun t => replay a P z f (opened r t) dir
            Charges.ChargesAt r a H 1 ∧ Charges.ChargesAt r a H 0 := by
  obtain ⟨R,fp,source,access,D,ρ,cp,test,contract,m,q,G,K,C,N,
    programs,controller,k,c,above,stages⟩ := price_point a
  refine ⟨Shared.Four.read_fp a reader,R,fp,source,access,D,ρ,cp,test,contract,m,q,G,K,C,N,
    programs,controller,k,c,above,fun U => ?_⟩
  obtain ⟨u,high,large,blind,physical,cost,x,board,y,h,T,r,e,d,aligned,linked,
    P,f,b,agreement,mid,group,order,paid,real,one,none,same,contrast,point,price⟩ := stages U
  have old := mem_FP_comp fp (Shared.Four.pack_fp P)
  exact ⟨u,high,large,blind,physical,cost,x,board,y,h,T,r,e,d,aligned,linked,
    P,f,b,agreement,mid,group,order,paid,real,one,none,same,contrast,point,old,
    fun dir => Shared.Four.priced_run a P dir handle r e aligned.latest (by omega)
      group.1.matching.distinct paid.2.2.1,price⟩

theorem exit_condition (L : Shared.Layout) {u : _root_.Weave.Anchored.Rows}
    (legal : _root_.Weave.Anchored.Accepts u) :
    (∃ v w, ∀ dir, Shared.Four.side L dir u v false ∧ Shared.Four.side L dir u w true) ∧
    (∀ dir, (∃ v w, Shared.Four.side L dir u v false ∧ Shared.Four.side L dir u w true ∧
      ∀ z, Shared.Four.bit v dir z=Shared.Four.bit w dir z) ↔ Complexity.P=Complexity.NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ B, ∃ k≥B, ∃ x y, Shared.Four.Mixed L u k x y ∧
        PNP.TriangleSimulation.signature k (Shared.Stored.board x)≠
        PNP.TriangleSimulation.signature k (Shared.Stored.board y)) := by
  obtain ⟨v,w,law,_⟩ := Shared.Four.individually L legal
  exact ⟨⟨v,w,law⟩,fun dir => Shared.Four.paired L dir legal,Shared.Four.criterion L legal⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.incoming
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.after_press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.exit_condition
