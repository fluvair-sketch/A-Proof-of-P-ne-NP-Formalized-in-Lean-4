import OwnCubePressPricePoint

/-! Conditional all-in-one result. At each selected common scale
the earliest actual release and the no-loss option have the same
early tag threshold. The old charge floor still holds. Only the
declared restricted readings obey the label condition. -/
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
set_option maxHeartbeats 3400000 in
theorem price_point (a : Supply) :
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
          ∀ dir, Turning (x:=x) a r e y z P f dir ∧ Settlement (x:=x) a r P f z dir ∧
            let H := fun t => replay a P z f (opened r t) dir
            Charges.ChargesAt r a H 1 ∧ Charges.ChargesAt r a H 0 := by
  obtain ⟨R,fp,source,access,D,ρ,cp,test,contract,m,q,G,K,C,N,
    programs,controller,k,c,above,stages⟩ := final_weave a
  refine ⟨R,fp,source,access,D,ρ,cp,test,contract,m,q,G,K,C,N,
    programs,controller,k,c,above,fun U => ?_⟩
  obtain ⟨u,high,large,blind,physical,cost,x,board,y,h,T,r,e,d,aligned,linked,
    P,f,b,agreement,mid,group,order,paid,real,one,none,same,contrast,price⟩ := stages U
  have point := Shared.meeting r a blind (by omega) aligned.latest
    group.1.matching.distinct paid.2.2.1 P
  exact ⟨u,high,large,blind,physical,cost,x,board,y,h,T,r,e,d,aligned,linked,
    P,f,b,agreement,mid,group,order,paid,real,one,none,same,contrast,point,price⟩

/-- A finite alphabet alone gives no tag-only updating rule.
This counterexample is a real fixed reader, obtained without a collapse. -/
theorem counter_reader :
    ∃ w : PNP.Transfer.Reader, ¬PNP.Transfer.Correct w ∧
    (∃ alpha : List (List ℕ), ∀ x p,
      PNP.TriangleSimulation.signature w.level (pair x p)∈alpha) ∧
    (∀ u, _root_.Weave.Anchored.Accepts u → ∀ L E, ∀ x y : Input E, ∀ mode,
      Shared.Protects w u (Shared.group L (Shared.Binary.code x y) mode)) ∧
    ∀ k U, ∃ n≥U, (∃ i j, Shared.SplitAt (3*n) k i j) ∧
      ∀ b, (Shared.Tags w (3*n) b ↔ 3*n≤b) := by
  obtain ⟨r,ok,_,miss⟩ := Shared.Scan.realize
  refine ⟨r,miss,PNP.Transfer.bounded_observations r,
    fun _ legal L _ => Shared.Scan.both ok legal L,fun k U => ?_⟩
  obtain ⟨u,ge,blind,split⟩ := Shared.cofinal_cut k U
  exact ⟨u,ge,split,Shared.correct_tags blind ok⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.price_point
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.counter_reader
