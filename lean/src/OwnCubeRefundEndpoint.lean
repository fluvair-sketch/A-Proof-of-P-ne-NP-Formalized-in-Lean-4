import OwnCubeRefundNet

/-! The old scale and the old eight tests are fixed first.
A comparison block is chosen under a common initial code and
two equal reports. The guarded instance used to choose the equal
reports can subsequently be replaced by ANY SAT word for the
arithmetic conclusions; no further choice of the block is needed. -/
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

open PNP.Replay (Slot)
open Bundle (Process Record)
open Weave.OddCube (Corner)
open Port (Board Dialogue)
open _root_.CoastlineQ.Own.Cube.Observation (visible)

variable {p : Bits} {n u K : ℕ}
    {T : Finset Bits} {F : Bits → Bits}

def OnGroup (s : Supply) (P : Pairs p n) (F : Bits → Bits) (T : Finset Bits)
    (z : Bits) (f : Slot (3*u) → Input n) (b : Fin (4*(3*u)) → Fin n) :=
  Selected s P F T z f b ∧ IndexSAT.Law s P F T f ∧
  (∀ i j, i≠j →
    (Switch.question P (f i) (f j)∈FP) ∧
    NPComplete {v | PNP.PrefixLanguage.Live (Switch.encode P v) (tape P (f i)++check (f j))}) ∧
  (∀ other, NetResult s P f b other) ∧
  (∀ other, ∀ k l, move s P other f l k * move s P other f k l=1) ∧
  (∀ other, ∀ k l, k≤l → ∀ q,
    q*(Switch.fixup s P other f k).card =
      q*(Switch.fixup s P other f l).card+q*(fresh s P other f k l).card ∧
    q*(Switch.paid s P other f l).card =
      q*(Switch.paid s P other f k).card+q*(fresh s P other f k l).card) ∧
  (∀ other, ∀ k, ∃ w : PNP.ArithmeticTransfer.Joint s u,
    Exact s P other f k w ∧
      (∀ old, ∃ net : Network w, net.count=1 ∧ (∀ i, net.source i=split s P other f old k) ∧
        (∀ q, sumCost net.parts q=w.charge q) ∧ (∀ q, rankCost net.parts q=w.charge q)) ∧
      (∀ q, 4*(3*u)≤q → ∀ net : Network w, w.charge q≤rankCost net.parts q)) ∧
  (∀ other, other∈Complexity.SAT.language → ∀ r, 1≤r →
     AtLevel (pulse (changeAtEnd s P other f) r) r ∧
     Divisible r (1-pulse (changeAtEnd s P other f) r) ∧
     ¬Divisible (r+1) (1-pulse (changeAtEnd s P other f) r) ∧
     Dyadic 0 (pulse (changeAtEnd s P other f) r))

theorem assemble {s : Supply} {P : Pairs p n} {z : Bits} {f : Slot (3*u) → Input n}
    {b : Fin (4*(3*u)) → Fin n} (high : 2≤u) (sel : Selected s P F T z f b) :
    OnGroup s P F T z f b := by
  have inj := sel.matching.distinct
  refine ⟨sel,IndexSAT.law sel.matching (by omega),fun i j ne =>
    ⟨Switch.question_fp P (f i) (f j),Switch.complete P _ _ (fun h => ne (inj h))⟩,
    settle_product sel high,fun other k l => loop s P other f k l,
    fun other _ _ le => exchange s P other f le,?_,
    fun other sat _ pos => on_actual s P other f inj sat (by omega) pos⟩
  intro other k
  obtain ⟨w,paid⟩ := paid_once s P other f k
  exact ⟨w,paid,fun old => share s P other f old k paid,fun q bits net =>
    (no_net_gain w (by omega) bits (paid.valid q) (paid.cost q) net).1⟩

set_option maxHeartbeats 2600000 in
theorem endpoint (s : Supply) :
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ 0<K ∧ 0<C ∧ ∀ u≥N,
      ∃ (x : Qualified m.A) (board : Board (3*u)) (y : Bits) (h : ℕ)
        (T : Finset Bits) (r : Record q m.A x.val board) (e : Corner ↪ Slot (3*u))
        (d : Dialogue Bool (2^(3*u)-1) 0),
        Plate.Aligned s m q G K u x board y h T r e d ∧ Integrated m q G C u x board h T r e ∧
        ∃ P : Pairs (Shore.page m.A x.val) (dimension (Shore.page m.A x.val)),
          Agreement m (Shore.page m.A x.val) T (visible board e) C P ∧
          ∀ z : Bits, ∃ (f : Slot (3*u) → Input (dimension (Shore.page m.A x.val)))
            (b : Fin (4*(3*u)) → Fin (dimension (Shore.page m.A x.val))),
            OnGroup s P m.D.fn T z f b := by
  obtain ⟨m,q,G,K,D,N,programs,k,pos,all⟩ := together s
  obtain ⟨A,legal⟩ := s.finite
  refine ⟨m,q,G,K,D,max N (max A.toFinset.card (400*D)),programs,k,pos,fun u limit => ?_⟩
  obtain ⟨x,board,y,h,T,r,e,d,aligned,link⟩ := all u (by omega)
  have rise : u≤(Shore.page m.A x.val).length := by
    rw [←aligned.stage.packet,aligned.stage.data.size]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ m.pos)
  refine ⟨x,board,y,h,T,r,e,d,aligned,link,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,P,data⟩ := link
  refine ⟨P,data,fun z => ?_⟩
  have cap := capacity data.scale pos (by omega) (by omega : A.toFinset.card≤u) rise
  obtain ⟨f,b,sel⟩ := extract (s:=s) aligned.stage.trail.final.core m.chooses P data.scale z
    (by omega : 0<3*u) legal cap
  exact ⟨f,b,assemble (by omega) sel⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.assemble
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.endpoint
