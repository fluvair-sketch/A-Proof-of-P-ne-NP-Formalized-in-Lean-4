import OwnCubePressConfluence

/-! Conditional joint endpoint for the original clocks and level.
The observations, physical cuts, negative ring, the two fixed-code
controls and the payments share one scale. This is not a proof of
strict_joint_replay. No admitted layer is imported. -/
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
theorem final_weave (a : Supply) :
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
          ∀ dir, Turning (x:=x) a r e y z P f dir ∧ Settlement (x:=x) a r P f z dir ∧
            let H := fun t => replay a P z f (opened r t) dir
            Charges.ChargesAt r a H 1 ∧ Charges.ChargesAt r a H 0 := by
  obtain ⟨R,fp,source,access,D,ρ,cp,test,contract,m,q,G,K,C,B,
    programs,controller,k,c,old⟩ := combined a
  obtain ⟨_,N,above,scales⟩ := Shared.Binary.net
  refine ⟨R,fp,source,access,D,ρ,cp,test,contract,m,q,G,K,C,N,
    programs,controller,k,c,above,fun U => ?_⟩
  obtain ⟨u,high,large,blind,physical,cost⟩ := scales (max U B)
  obtain ⟨x,board,y,h,T,r,e,d,aligned,linked,P,f,b,agreement,mid,group,order,paid,
    real,one,none,same,price⟩ := old u (by omega)
  have result := confluence aligned test contract group large blind
  exact ⟨u,by omega,large,blind,physical,cost,x,board,y,h,T,r,e,d,aligned,linked,
    P,f,b,agreement,mid,group,order,paid,real,one,none,same,result,price⟩

theorem remaining {D : Bits → Bits} {ρ : Polynomial ℕ}
    (fp : D∈FP) (test : Shared.Second D) (contract : Saturation.Drop.Contract ρ) :
    let A := Feedback.Native.Example.source
    (PNP.ArithmeticTransfer.SourceTransfer ↔ Shared.all_pages ρ D) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ H k, ∃ pad≥H, ¬Shore.real A pad ∧ Shore.page A pad∉Shore.Q ∧
        k<Shared.cutoff A pad ρ D) ∧
    (∀ s : Supply, ∀ pad, Shared.cutoff A pad ρ D≤s.reader.level) :=
  ⟨Shared.labelled test contract,Shared.fixed_negative fp test contract,
    fun s pad => cap s _ pad ρ D⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.final_weave
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.remaining
