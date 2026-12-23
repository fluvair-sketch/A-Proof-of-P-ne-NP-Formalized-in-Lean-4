import OwnCubePressReader

/-! One joint endpoint. Fix the SAT reduction and the machines
before the scale. Use the actual last failed code to start the
press-and-translate chain, preserve the original prefix group by
a permutation, and pay for both readings on that same group. -/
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
open Saturation hiding W
open Feedback.Native (demand)

variable {s : Supply} {m : Machines} {q : Process m} {G R : Bits → Bits}
    {K u h n : ℕ} {x : Qualified m.A} {board : Board (3*u)} {y : Bits} {T : Finset Bits}
    {r : Record q m.A x.val board} {e : Corner ↪ Slot (3*u)}
    {d : Dialogue Bool (2^(3*u)-1) 0}
    {P : Pairs (Shore.page m.A x.val) n}
    {f : Slot (3*u) → Input n} {b : Fin (4*(3*u)) → Fin n}

local notation "ori" => Weave.OddCube.origin

open _root_.CoastlineQ.Own.Cube.Observation (visible)

def Settlement (s : Supply) (r : Record q m.A x.val board)
    (P : Pairs (Shore.page m.A x.val) n) (f : Slot (3*u) → Input n) (z : Bits) (dir : Bool) :=
  let H := fun t => replay s P z f (opened r t) dir
  let stop := H (r.clock r.last+2)
  ∃ w : ℕ → PNP.ArithmeticTransfer.Joint s u,
    Accounting r H w ∧
    (∀ a b, (draw r w a b=1 ↔ a=id ∧ ∀ i, b i≠i) ∧ draw r w a a=0) ∧
    (∃ b : Slot (3*u) → Slot (3*u), (∀ i, b i≠i) ∧
      ∃ v : PNP.ArithmeticTransfer.Joint s u,
        v.run=stop ∧ Matches r w id b v ∧
        (∀ k, v.precise k ∧ v.charge k=k*2^(3*u) ∧
          v.charge k=(∑ i, debit r w k i) ∧ v.charge k=(∑ i, credit r w k i)) ∧
        (∀ i j, event s dir (ask P z (f i) (f j)) ↔ i=j) ∧
        (∀ i j, let U := pair (ask P z (f i) (f j)) (IndexSAT.check (f (b j)))
                sample s dir false U=true ∧ sample s dir true U≠true ↔ i=j)) ∧
    ∀ a b v, Matches r w a b v → a=id ∧ (∀ i, b i≠i) ∧
      ∀ k, k*2^(3*u)≤v.first.price k

theorem settlement {z : Bits} (pos : 0<u) (yes : z∈SAT.language)
    (sorted : Sorted r f) (inj : Function.Injective f) (dir : Bool) :
    Settlement (x:=x) s r P f z dir := by
  let H := fun t => replay s P z f (opened r t) dir
  have view (t) : (H t).Zhat-(H t).F=mask (opened r t) :=
    (run_total s P z f _ dir).trans (observed s P z f _ dir inj yes)
  obtain ⟨w,law⟩ := Press.family r s H view
  have right : (H (r.clock r.last+2)).Zhat-(H (r.clock r.last+2)).F=1 := by
    rw [view,(times r).1,sealed]
  have size : 1<Fintype.card (Slot (3*u)) := by
    rw [Fintype.card_fin];exact Nat.one_lt_two_pow (by omega)
  let _ : Nontrivial (Slot (3*u)) := Fintype.one_lt_card_iff_nontrivial.mp size
  choose a away using fun i : Slot (3*u) => exists_ne i
  obtain ⟨v,run,meet,cost⟩ := issue r law _ right away
  exact ⟨w,law,fun a b => ⟨(which r law a b).2.1,(which r law a b).2.2.1⟩,
    ⟨a,away,v,run,meet,cost,fun i j => (event_iff s dir P z (f i) (f j)).trans inj.eq_iff,
      fun i j => (public_jump s dir P yes sorted inj i j (a j) (away j)).2.trans
        ((event_iff s dir P z (f i) (f j)).trans inj.eq_iff)⟩,
    fun _ _ _ link => necessary r law _ link⟩

def Public (s : Supply) :=
  ∀ dir, pairRead s dir∈FP ∧ FPPred (event s dir) ∧
    ∀ strict, FPPred (rowOpen s dir strict) ∧ FPPred (fun u => sample s dir strict u=true)

set_option maxHeartbeats 3300000 in
theorem result (a : Supply) :
    ∃ (R : Bits → Bits), R∈FP ∧ SourceTest R ∧ Public a ∧
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ 0<K ∧ 0<C ∧ ∀ u≥N,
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
          ∀ dir, Turning (x:=x) a r e y z P f dir ∧ Settlement (x:=x) a r P f z dir := by
  obtain ⟨R,fp,test,_⟩ := reduce
  obtain ⟨m,q,G,K,C,N,program,k,c,pages⟩ := Refund.endpoint a
  refine ⟨R,fp,test,fun dir => ⟨transmitted a dir,event_fp a dir,fun strict =>
    ⟨row_fp a dir strict,sample_fp a dir strict⟩⟩,
    m,q,G,K,C,max N 2,program,k,c,fun u large => ?_⟩
  have big : 2≤u := by omega
  obtain ⟨x,base,y,h,T,r,e,d,aligned,linked,P,agree,all⟩ := pages u (by omega)
  let p := Shore.page m.A x.val
  let z := R (pair p (r.code r.last).encode)
  obtain ⟨f,b,on⟩ := all z
  obtain ⟨σ,order,sel⟩ := order_rows r on.1
  have group := Refund.assemble big sel
  have valid : p∈Shore.dom := NativeSafety.uniformCompactDomain_own _ _
  have hit : z∈SAT.language := from_fault test valid (r.correct r.last)
  exact ⟨x,base,y,h,T,r,e,d,aligned,linked,P,f ∘ σ,b,agree,(keys P a fp).1,group,order,
    archive test big aligned group,fun dir =>
    ⟨pivot aligned (by omega) hit sel.matching.distinct dir,
      settlement (by omega) hit order sel.matching.distinct dir⟩⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.settlement
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.result
