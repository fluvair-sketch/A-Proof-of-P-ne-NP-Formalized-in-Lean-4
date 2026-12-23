import OwnCubePressRefund

/-! Same physical threshold, same history and retained second
matrix. At the first genuine loss the original K15 criterion
changes. For each early budget there is an exact least first
charge and a simultaneous optimal total. -/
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
open Binary (BlindAt)
open Bundle (Process Record)
open Port (Board)
open Refund (material)
local notation "ori" => Weave.OddCube.origin

variable {u j l n b k : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B) {U : Rows}
    {s : Supply} {p z : Bits} {P : Pairs p n} {f : Slot (3*u) → Input n}
    {e : Corner ↪ Slot (3*u)} (dir : Bool)

theorem contains_last {t : ℕ} (live : (opened r t).Nonempty) : r.last∈opened r t := by
  obtain ⟨i,h⟩ := live
  by_cases eq : i=r.last
  · exact eq ▸ h
  have lt := r.latest _ eq
  rw [time_iff] at h ⊢
  omega

theorem detected (latest : e ori=r.last) (inj : Function.Injective f)
    (sat : z∈SAT.language) (t : ℕ) :
    SecondExchange.total K15Code.f (sectionCube s P z f (opened r t) dir e)=1 ↔
      opened r t=∅ := by
  constructor
  · intro ok
    by_contra ne
    have atLast : e ori∈opened r t := latest.symm ▸ contains_last r (Finset.nonempty_iff_ne_empty.mpr ne)
    have full : (fun a => sectionCube s P z f (opened r t) dir e a ori)=(fun _ => true) := by
      funext a
      apply (observed_cube s P z f _ dir inj sat _ _ _).mpr
      by_cases h : a = ori
      · exact .inr (h.symm ▸ atLast)
      exact .inl h
    rw [←ThreeBarriers.same_fold,LocalNatural.accept_iff SecondExchange.odd_k15] at ok
    have edge := ok ori
    rw [full] at edge
    exact Bool.false_ne_true (show false=true from edge)
  intro empty
  have unchanged : sectionCube s P z f (opened r t) dir e=realCube s P z f e dir true := by
    funext i j
    simp [sectionCube,empty]
  rw [unchanged]
  exact (fixed_entry s P z f e r inj dir).2

def Amounts (L : Layout) (U : Rows) (b : ℕ) (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot (3*u) → Input n) (k : ℕ) :=
  {price : ℕ | ∃ (t : ℕ) (a v : Reader) (w : PNP.ArithmeticTransfer.Joint s u),
    side L U a false ∧ side L U v true ∧ Tags v (3*u) b ∧
    slots (3*u) a v = opened r t ∧ w.run=replay s P z f (opened r t) dir ∧
    material w.second=actual (3*u) v ∧ w.precise k ∧ w.first.price k=price}

theorem minimum_paid (blind : BlindAt u) (legal : Accepts U) (L : Layout)
    (pos : 0<u) (bits : 4*(3*u)≤k) (latest : e ori=r.last)
    (sat : z∈SAT.language) (P : Pairs p n) (inj : Function.Injective f) (b : ℕ) :
    let d := lowerCost (3*u) b
    IsLeast (Amounts r dir L U b s P z f k) (k*d) ∧
    ∃ (t : ℕ) (a v : Reader) (w : PNP.ArithmeticTransfer.Joint s u),
      side L U a false ∧ side L U v true ∧ Tags v (3*u) b ∧
      slots (3*u) a v = opened r t ∧ (opened r t).card=d ∧
      w.run=replay s P z f (opened r t) dir ∧
      material w.first=diag (opened r t) ∧ material w.second=actual (3*u) v ∧
      (SecondExchange.total K15Code.f (sectionCube s P z f (opened r t) dir e)=1 ↔ 3*u≤b) ∧
      ∀ q, w.precise q ∧ w.first.price q=q*d ∧
        w.second.price q=q*(2^(3*u)-d) ∧ w.charge q=q*2^(3*u) := by
  obtain ⟨t,stage,valid⟩ := switch_time r blind legal L b
  have read := (run_total s P z f (opened r t) dir).trans (observed s P z f _ dir inj sat)
  obtain ⟨a,v,w,left,right,paid,set,run,x,y,_,_,_,_,fee⟩ :=
    tagged_payment L U s _ legal ((valid t).mpr stage.ge) read
  have cost (q) := fee q
  have complement : ((opened r t)ᶜ).card=2^(3*u)-lowerCost (3*u) b := by
    rw [Finset.card_compl,Fintype.card_fin,stage]
  have charge (q) := (cost q).2.1.trans (congrArg (q*·) stage)
  refine ⟨⟨⟨t,a,v,w,left,right,paid,set,run,y,(cost k).1,charge k⟩,?_⟩,
    t,a,v,w,left,right,paid,set,stage,run,x,y,?_,fun q =>
      ⟨(cost q).1,charge q,(cost q).2.2.1.trans (congrArg (q*·) complement),(cost q).2.2.2⟩⟩
  · rintro _ ⟨_,_,_,w,yep,no,tag,_,_,same,ok,rfl⟩
    exact protected_floor blind legal yep no tag w same pos bits ok
  rw [detected r dir latest inj sat,←Finset.card_eq_zero,stage,lowerCost]
  split <;> omega
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.contains_last
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.detected
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.minimum_paid
