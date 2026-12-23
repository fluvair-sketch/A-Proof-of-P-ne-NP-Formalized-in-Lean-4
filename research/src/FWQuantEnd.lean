import FWQuantRows

/-! Specialize the two quantifier orders to the genuine clock cuts.
    Even on a fixed replay, two raw trial names alone do not parameterize
    an obstruction to every allowed book at large scales. -/
namespace FinalWeave.QuantEnd
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot Book Run Accurate)
open PNP.Weaving (Supply)
open Pairs (Input)
open Paid (Vec)
open QuantDirection (Tests visible evenTrials cover)
open QuantRows (cheap handles)
open scoped Classical
noncomputable section
variable {u n j l J : ℕ} {m : Cube.Machines} {q : Process m} {A : TM j}
    {B : Port.Board (3*u)} {p z : Bits} {s : Supply}
    {P : Pairs p n} {f : Slot (3*u) → Input n}

def comparison (S U : Finset (Slot (3*u))) (r : Run (3*u)) (p : Bits) :=
  (∀ X Y, ∃ w, cheap r w ∧ handles p S U X Y w) ∧
  (∀ w, cheap r w →
    ∃ x y, MergeLimit.half x ∧ MergeLimit.half y ∧ ¬QuantSwap.solves w S U x y) ∧
  (∀ (R : Tests (3*u)), evenTrials R → ∀ k, 4*(3*u)≤k →
    ((∀ w : Book (3*u), w.run=r → Accurate w k → visible w S U R → k*2^(3*u)<w.total k)
      ↔ cover R S U)) ∧
  (QuantCount.directions S U).card=3*2^(2^(3*u)-3)

theorem aligned (rec : Record q A l B) (pos : 0<J) (large : 100*J≤u)
    (size : B.page.length=J*2^u) (paid : StopJoint.charged s rec P f z) :
    let S := Press.opened rec (rec.clock rec.last+1)
    ∃ t, let U := Press.opened rec t
      S={rec.last} ∧ S ⊂ U ∧ U.card=2^(3*u)/2 ∧
      ∀ r, comparison S U r B.page := by
  intro S
  have gap := QuantRows.row_gap B pos large size
  have wide : 2≤3*u := by omega
  obtain ⟨t,single,sub,half,_⟩ := StopJoint.first_and_half rec (by omega) paid
  let U := Press.opened rec t
  change S={rec.last} at single
  change S ⊂ U at sub
  change U.card=2^(3*u)/2 at half
  obtain ⟨j,uj,sj⟩ := Finset.exists_of_ssubset sub
  have out : ∃ k, k∉U := by
    by_contra! all
    rw [Finset.eq_univ_of_forall all,Finset.card_univ,Fintype.card_fin] at half
    have p := Nat.two_pow_pos (3*u)
    omega
  obtain ⟨k,uk⟩ := out
  have si : rec.last∈S := single.symm ▸ Finset.mem_singleton_self _
  refine ⟨t,single,sub,half,fun r =>
    ⟨QuantRows.any_map r sub.1 si sj uj uk wide B.page gap,?_,
    fun R legal _ bits => QuantDirection.exact r R legal sub.1 si sj uj uk (by omega) bits,
    QuantCount.count sub.1 si sj uj uk wide⟩⟩
  intro w h
  obtain ⟨ok,fee⟩ := h.2 (4*(3*u))
  obtain ⟨v,_,⟨x,y,l,d,eq⟩,no⟩ :=
    QuantSwap.trap sub.1 si sj uj uk wide le_rfl ok fee.le
  exact ⟨x,y,l,d,no _ _ eq⟩

set_option maxHeartbeats 1800000 in
theorem actual (s : Supply) (L : ℕ) :
    ∃ (m : Cube.Machines) (q : Process m) (l h u n : ℕ) (B : Port.Board (3*u))
      (r : Record q m.A l B) (P : Pairs (Shore.page m.A l) n)
      (f : Slot (3*u) → Input n) (e : _root_.Weave.OddCube.Corner ↪ Slot (3*u))
      (R : Bits → Bits),
      L≤u ∧ StopJoint.result s q l h B r P f e R ∧
      let S := Press.opened r (r.clock r.last+1)
      ∃ t, let U := Press.opened r t
        S={r.last} ∧ S ⊂ U ∧ U.card=2^(3*u)/2 ∧
        ∀ run, comparison S U run B.page := by
  obtain ⟨R,_,src,_,_,_,_,_,_,m,q,_,_,_,_,_,_,_,_,_,stages⟩ := Press.price_point s
  obtain ⟨u,hi,big,_,_,_,x,B,y,h,T,r,e,_,stage,_,P,f,_,_,_,group,_⟩ :=
    stages (max L (100*m.J))
  let p := Shore.page m.A x.val
  let c := SourcePanel.lastCode q p h
  have valid : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own _ _
  have inj := group.1.matching.distinct
  have bad : p∉Shore.Q := Shore.no x.property
  have final := stage.stage.trail.final
  have late := stage.stage.entries.2
  have fee : c.length≤p.length^3 := (final.rows (h-1) (by omega)).2.1.2.1
  obtain ⟨freeze,turn⟩ := SourceStop.frozen_twist final valid P f e src inj
  have sat := (Press.crossed_iff P (R (Complexity.pair p c)) f e inj).2.mp (turn c fee).2
  have paid := StopJoint.every_time s r (by omega) P f inj sat
  exact ⟨m,q,x.val,h,u,_,B,r,P,f,e,R,(max_le_iff.mp hi).1,
    ⟨stage.stage.packet,x.property,StopJoint.reject m.dec bad,bad,freeze,fee,
      (StopCross.no_iff P f e src valid inj).mp bad,(turn c fee).2,
      stage.latest,paid,StopJoint.at_clock s r x.property P f e stage.latest inj sat⟩,
    aligned r m.pos (max_le_iff.mp hi).2 stage.stage.data.size paid⟩

end
end FinalWeave.QuantEnd
#print axioms FinalWeave.QuantEnd.aligned
#print axioms FinalWeave.QuantEnd.actual
