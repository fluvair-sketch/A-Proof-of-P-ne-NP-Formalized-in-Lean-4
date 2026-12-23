import OwnCubePressCrossCost

/-! Read the two native questions on the very same qualified page.
The inherited global reader separates the two opposite sources at
its own, fixed level. A lower bound beyond that level is not asserted. -/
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
open Saturation hiding W
local notation "ori" => Weave.OddCube.origin

theorem distinguishes (s : Supply) (x y : Bits)
    (on : x∈SAT.language) (off : y∉SAT.language) :
    Shared.view s.reader.level x≠Shared.view s.reader.level y := by
  intro same
  have equal := congrArg s.reader.decode same
  have first : s.reader.answers (Shared.send x) [false,true]=true :=
    (s.correct _ _).mpr ((Shared.truth x _ _).mpr ⟨rfl,.inr on⟩)
  have bad := (Shared.truth y false true).mp
    ((s.correct _ _).mp (equal.symm.trans first))
  exact off (bad.2.resolve_left (by decide))

theorem cap (s : Supply) {j : ℕ} (M : TM j) (pad : ℕ) (ρ : Polynomial ℕ) (D : Bits → Bits) :
    Shared.cutoff M pad ρ D≤s.reader.level := by
  by_contra! high
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,on,off⟩,eq⟩ := Shared.threshold.mpr high
  exact distinguishes s _ _ on off eq

def Boundaries {j n E : ℕ} (M : TM j) (pad : ℕ) (ρ : Polynomial ℕ)
    (s : Supply) (R D : Bits → Bits) (P : Pairs (Shore.page M pad) n)
    (f : Slot E → Input n) (e : Corner ↪ Slot E) :=
  let p := Shore.page M pad
  (∀ L : Shared.Layout, ∀ c : Bits, c.length≤p.length^3 →
    ∀ mode, Shared.Protects Shared.always s.middle (Shared.group L (R (pair p c)) mode)) ∧
  1<Shared.cutoff M pad ρ D ∧ Shared.cutoff M pad ρ D≤s.reader.level ∧
  ∃ c d, Shared.TwoOn M pad ρ D c d ∧
    Shared.view s.reader.level (D (pair p c.encode))≠Shared.view s.reader.level (D (pair p d.encode)) ∧
    twist P (R (pair p c.encode)) f e ∧ twist P (R (pair p d.encode)) f e ∧
    twist P (D (pair p c.encode)) f e ∧ ¬twist P (D (pair p d.encode)) f e

theorem on_board (s : Supply) {j n E : ℕ} {M : TM j} {pad : ℕ} {ρ : Polynomial ℕ}
    {R D : Bits → Bits} (P : Pairs (Shore.page M pad) n)
    (f : Slot E → Input n) (e : Corner ↪ Slot E)
    (inj : Function.Injective f) (first : SourceTest R) (second : Shared.Second D)
    (contract : Drop.Contract ρ) (own : Shore.real M pad) (alive : M.qstart≠M.qhalt)
    (big : 131072≤(Shore.page M pad).length) :
    Boundaries M pad ρ s R D P f e := by
  have dom : Shore.page M pad∈Shore.dom := NativeSafety.uniformCompactDomain_own _ _
  have two := Shared.two_on second contract alive big
  exact ⟨fun L => (Shared.page L first dom s.legal).1.mp (Shore.no own),
    Shared.start second contract alive big,cap s _ _ _ _,
    _,_,two,distinguishes s _ _ two.2.2.2.2.2.2.1 two.2.2.2.2.2.2.2,
    Shared.contrasts two P f e inj first⟩

set_option maxHeartbeats 3200000 in
theorem combined (a : Supply) :
    ∃ (R : Bits → Bits), R∈FP ∧ SourceTest R ∧ Public a ∧
    ∃ (D : Bits → Bits) (ρ : Polynomial ℕ), D∈FP ∧ Shared.Second D ∧ Saturation.Drop.Contract ρ ∧
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ Orbit.controller m∈FP ∧ 0<K ∧ 0<C ∧ ∀ u≥N,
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
          Boundaries m.A x.val ρ a R D P f e ∧
          ∀ dir, Turning (x:=x) a r e y z P f dir ∧ Settlement (x:=x) a r P f z dir ∧
            let H := fun t => replay a P z f (opened r t) dir
            Charges.ChargesAt r a H 1 ∧ Charges.ChargesAt r a H 0 := by
  obtain ⟨D,dFp,test⟩ := Shared.second_source
  obtain ⟨ρ,contract⟩ := Shore.contract
  obtain ⟨R,fp,source,law,m,q,G,K,C,N,program,controller,k,c,all⟩ := Press.endpoint a
  refine ⟨R,fp,source,law,D,ρ,dFp,test,contract,m,q,G,K,C,max N 131072,program,controller,
    k,c,fun u high => ?_⟩
  obtain ⟨x,board,y,h,T,r,e,d,aligned,linked,P,f,b,agreement,mid,group,order,paid,
    real,one,none,price⟩ := all u (by omega)
  have rise : u≤(Shore.page m.A x.val).length := by
    rw [←aligned.stage.packet,aligned.stage.data.size]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ m.pos)
  obtain ⟨_,_,run,_⟩ := m.dec
  have active := Cylinder.alive m.A run
  have inj := group.1.matching.distinct
  exact ⟨x,board,y,h,T,r,e,d,aligned,linked,P,f,b,agreement,mid,group,order,paid,
    real,one,none,on_board a P f e inj source test contract x.property active (by omega),
    fun dir => ⟨(price dir).1,(price dir).2,
      Charges.on_actual r a P f (by omega) paid.2.2.1 inj dir⟩⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.distinguishes
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.cap
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.on_board
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.combined
