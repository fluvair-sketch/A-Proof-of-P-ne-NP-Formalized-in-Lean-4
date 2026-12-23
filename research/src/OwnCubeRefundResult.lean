import OwnCubeRefundConservation

/-! Executable proof interface for the return argument. The
old joint closing theorem supplies the matched group. On that
same group the new loop restores both registers, emits the
kernel at every lap, and has an exact settled price. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {p : Bits} {n u : ℕ}
    {s : Supply} {P : Pairs p n} {z : Bits} {f : Slot (3*u) → Input n}
    {T : Finset Bits} {F : Bits → Bits} {b : Fin (4*(3*u)) → Fin n}

def CyclePrice (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n) :=
  let a := initial s P z f
  a.exposed=1 ∧ a.code.rank=2^(3*u) ∧
  ∀ i j, i≠j →
    (∀ k, a.roundsAt i j k=a ∧ (a.roundsAt i j k).output i j=1) ∧
    a.square i j=(if z∈Complexity.SAT.language then 4*((2:ℝ)^(3*u)-1) else 0) ∧
    a.square i i=a.square i j+1 ∧
    (∀ q, 4*(3*u)≤q → ∀ d, ∀ parts : Fin d → Piece (3*u),
      (∑ k, (parts k).matrix)=a.exposed → q*2^(3*u)≤rankCost parts q) ∧
    ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=Switch.run s P z f (n+n+1) ∧ material w.first=0 ∧
      (∀ k, material w.second=(a.roundsAt i j k).output i j) ∧
      w.first.G+w.second.G=0 ∧ w.first.L=0 ∧ w.second.L=0 ∧
      (∀ q, w.precise q ∧ w.charge q=q*2^(3*u)) ∧
      ∀ q, 4*(3*u)≤q → ∀ v : Network w, q*2^(3*u)≤rankCost v.parts q

theorem exact_return (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot (3*u) → Input n) (inj : Function.Injective f) (positive : 0<u) :
    CyclePrice s P z f := by
  refine ⟨before_any_round s P z f inj,(exact_rank s P z f inj (by omega)).1,fun i j ne => ?_⟩
  obtain ⟨start,endAt⟩ := income s P z f inj ne
  have cycle := cycles s P z f inj ne
  obtain ⟨w,time,zero,active,large,l,r,price⟩ := reissued (f:=f) s P z inj
  refine ⟨cycle,start,endAt,fun q bits d parts h =>
    (no_free_round s P z f inj (by omega) bits ne parts h).1,
    w,time,zero,fun k => active.trans ((restore s P z f inj).trans (cycle k).2.symm),
    large,l,r,price,fun q bits net => ?_⟩
  exact (shared w positive bits (price q).1 net).1

theorem result (high : 2≤u) (on : OnGroup s P F T z f b) (v : Bits) :
    NetResult s P f b v ∧ CyclePrice s P v f ∧
    (v∈Complexity.SAT.language → Active s P v f b) ∧
    (v∉Complexity.SAT.language → ∀ t, changeAtEnd s P v f=0 ∧ value s P v f t=1) :=
  ⟨on.2.2.2.1 v,exact_return s P v f on.1.matching.distinct (by omega),
    activated on.1 high v,quiet on.1.matching.distinct s P v⟩

open PNP.Replay (Slot)
open Bundle (Process Record)
open Weave.OddCube (Corner)
open Port (Board Dialogue)
open _root_.CoastlineQ.Own.Cube.Observation (visible)

set_option maxHeartbeats 3000000 in
theorem combined_result (a : Supply) :
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ 0<K ∧ 0<C ∧ ∀ u≥N,
      ∃ (x : Qualified m.A) (board : Board (3*u)) (y : Bits) (h : ℕ)
        (T : Finset Bits) (r : Record q m.A x.val board) (e : Corner ↪ Slot (3*u))
        (d : Dialogue Bool (2^(3*u)-1) 0),
        Plate.Aligned a m q G K u x board y h T r e d ∧ Integrated m q G C u x board h T r e ∧
        ∃ P : Pairs (Shore.page m.A x.val) (dimension (Shore.page m.A x.val)),
          Agreement m (Shore.page m.A x.val) T (visible board e) C P ∧
          ∀ z : Bits, ∃ (f : Slot (3*u) → Input (dimension (Shore.page m.A x.val)))
            (b : Fin (4*(3*u)) → Fin (dimension (Shore.page m.A x.val))),
            OnGroup a P m.D.fn T z f b ∧ ∀ v, NetResult a P f b v ∧ CyclePrice a P v f ∧
              (v∈Complexity.SAT.language → Active a P v f b) ∧
              (v∉Complexity.SAT.language → ∀ t, changeAtEnd a P v f=0 ∧ value a P v f t=1) := by
  obtain ⟨m,q,G,K,D,N,programs,k,pos,all⟩ := closing a
  refine ⟨m,q,G,K,D,max N 2,programs,k,pos,fun j limit => ?_⟩
  obtain ⟨x,board,y,h,U,r,e,d,aligned,link,R,same,choose⟩ := all j (by omega)
  refine ⟨x,board,y,h,U,r,e,d,aligned,link,R,same,fun z => ?_⟩
  obtain ⟨f,b,group,_⟩ := choose z
  exact ⟨f,b,group,result (by omega) group⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.exact_return
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.result
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.combined_result
