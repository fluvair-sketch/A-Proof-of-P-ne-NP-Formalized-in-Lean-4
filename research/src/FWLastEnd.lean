import FWLastArchive

/-! Distinguish two readings of the last-row proposal. Local gate
    prices and the invoice admit unqualified controls. Global gate
    correctness with the selected archive has the original strength. -/
namespace FinalWeave.LastStep
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open Feedback.Native (agrees demand)
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (log answer failure)
open PNP.Weaving (Supply)
open PNP.Replay (Slot Run)
open Pairs (Input)
open _root_.Weave.OddCube (Corner origin)
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {F H R : Bits → Bits} {p : Bits} {t u n i b j l : ℕ} {T : Finset Bits}
    {A : TM j} {e : Corner ↪ Slot (3*u)}

/-- Only the run and b auxiliary bits are visible. The requested output
    may be any failing row in T. For archived answers it is unique in T. -/
def locator (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (e : Corner ↪ Slot (3*u)) (F H R : Bits → Bits) (T : Finset Bits) (t b : ℕ) :=
  ∃ (tag : Fin (t+1) → Input b) (read : Run (3*u) → Input b → Bits),
    ∀ k : Fin (t+1), let c := answer F H p k.val
                     let z := read (account s P f e R c) (tag k)
                     z∈T ∧ ¬demand p c z

theorem capacity (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f)
    (pos : 0<u) (data : selected p t F H T u e i)
    (reads : locator s P f e F H R T t b) : t+1 ≤ 2^b ∧ 3*u<b := by
  obtain ⟨tag,read,law⟩ := reads
  obtain ⟨w,_,all⟩ := all_codes data.1 s P f e src valid inj pos
  have identifies (k : Fin (t+1)) : read w.run (tag k)=failure F H p k.val := by
    have a := (data.1.rows k.val k.isLt).2.1
    rw [(all _ a.2.1).2]
    exact (a.2.2 _ (law k).1).mp (law k).2
  have unique : Function.Injective tag := by
    intro x y same
    apply data.1.different
    exact (identifies x).symm.trans ((congrArg (read w.run) same).trans (identifies y))
  have cap : t+1≤2^b := by
    simpa [Input] using Fintype.card_le_of_injective tag unique
  have many := data.2.1.trans data.2.2.1
  refine ⟨cap,?_⟩
  by_contra! le
  have small := Nat.pow_le_pow_right (by decide : 0<2) le
  omega

/-- One full run for all candidates, plus the known two possible
    meanings of "last". This statement does not assume a merge exists. -/
def stalled (s : Supply) (A : TM j) (l : ℕ) :=
  let p := Shore.page A l
  Shore.real A l ∧
    ∃ (t u n : ℕ) (F H R : Bits → Bits) (T : Finset Bits)
      (P : Pairs p n) (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)) (i : ℕ),
      selected p t F H T u e i ∧ i<t ∧
      agrees p (answer F H p t) (log F H p t).tests ∧
      ¬demand p (answer F H p t) (failure F H p t) ∧
      ¬repair p (log F H p t).tests (failure F H p t) ∧
      ¬locator s P f e F H R T t (3*u) ∧
      ∃ w : PNP.ArithmeticTransfer.Joint s u,
        (∀ q, w.precise q ∧ w.charge q=q*2^(3*u) ∧
          w.first.price q=q ∧ w.second.price q=q*(2^(3*u)-1)) ∧
        ∀ c : Bits, c.length≤p.length^3 →
          Press.twist P (R (Complexity.pair p c)) f e ∧ w.run=account s P f e R c

theorem at_end (s : Supply) :
    ∃ (j : ℕ) (A : TM j) (l : ℕ), stalled s A l := by
  obtain ⟨j,A,l,t,u,n,F,H,R,T,P,f,e,i,own,_,pos,_,_,_,src,inj,data⟩ := actual s 1
  have valid : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  have early := data.2.2.2.1.trans_le data.2.2.1
  obtain ⟨keep,miss,_⟩ := terminal data.1
  exact ⟨j,A,l,own,t,u,n,F,H,R,T,P,f,e,i,data,early,keep,miss,
    fun yes => (Nat.lt_irrefl _) ((on_core data.1 (Nat.lt_succ_self t) le_rfl).mp yes),
    fun read => (Nat.lt_irrefl _) (capacity s P f src valid inj pos data read).2,
    all_codes data.1 s P f e src valid inj pos⟩

/-- The claim that no such terminal state is possible even for the
    all-input gate. The reverse implication below is by empty supply. -/
def no_stall :=
  ∀ (s : Supply) (g : Bits → Bits) (d : Three.Gate), g∈FP →
    (∀ x, Thread.Built x (g x)) → Three.ExactGate g d →
    ∀ (j : ℕ) (A : TM j) (l : ℕ), ¬stalled s A l

theorem strength : no_stall ↔ Complexity.P ≠ Complexity.NP := by
  constructor
  · intro never eq
    obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse eq
    obtain ⟨g,fp,built,d,gate⟩ := global_gate s
    obtain ⟨j,A,l,last⟩ := at_end s
    exact never s g d fp built gate j A l last
  exact fun sep s => (sep (CoastlineQ.Own.Source.supply ⟨s⟩)).elim

/-- Unconditional separation of the local symptoms from the requested
    advance. This negative-control source deliberately lacks real. -/
theorem local_control :
    ∃ g∈FP, (∀ x, Thread.Built x (g x)) ∧ Endgame.Ready g Uniform.reader ∧
      ∃ R∈FP, Press.SourceTest R ∧ ∀ E≥3, ∃ N, ∀ l≥N,
        let A := Feedback.Native.Example.source
        let p := Shore.page A l
        ¬Shore.real A l ∧ ShoreControl.Surface g R p E ∧ ¬step_all p ∧
        ∃ (T : Finset Bits) (r : Bits) (c : Bits), FinalWeave.Cube.Core p T ∧
          r∈T ∧ agrees p c (T.erase r).toList ∧ ¬demand p c r ∧
          ¬repair p (T.erase r).toList r := by
  obtain ⟨g,fp,built,ready,R,fast,src,all⟩ := ShoreControl.example_family
  refine ⟨g,fp,built,ready,R,fast,src,fun E wide => ?_⟩
  obtain ⟨N,tail⟩ := all E wide
  refine ⟨N,fun l large => ?_⟩
  obtain ⟨valid,no,wrong,view⟩ := tail l large
  let p := Shore.page Feedback.Native.Example.source l
  obtain ⟨T,core⟩ := Cube.core_exists valid no
  obtain ⟨P,rest⟩ := view
  let r := P.row ⟨0,by omega⟩ false
  have common := Cube.member.mp (P.required ⟨0,by omega⟩ false)
  obtain ⟨c,single⟩ := (Cube.mandatory_iff valid no).mp common
  obtain ⟨inside,keep,blocked⟩ := physical_last core single
  exact ⟨wrong,⟨P,rest⟩,fun step => no ((step_all_iff valid).mp step),
    T,r,c,core,inside,keep,(single.2.2 _ single.2.1).mpr rfl,blocked⟩

end
end FinalWeave.LastStep
#print axioms FinalWeave.LastStep.capacity
#print axioms FinalWeave.LastStep.at_end
#print axioms FinalWeave.LastStep.strength
#print axioms FinalWeave.LastStep.local_control
