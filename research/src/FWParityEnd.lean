import FWParityOrder

/-! The same conditional archive, same original public gate and
    price, at all sufficiently large chosen scales. The uniform
    reduction of a supplied list is distinct from the older failure
    reduction of a candidate. -/
namespace FinalWeave.Parity
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees widthOK pack)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R g : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open _root_.Weave.OddCube (Corner origin)
variable {gate : Three.Gate} {m : ℕ} {M : TM m} {U : ℕ → ℕ}
    {mach : Cube.Machines} {pr : Process mach} {u l h : ℕ}
    {b : Port.Board (3*u)} {G J B S : Bits → Bits}

def sequence (R g : Bits → Bits) (gate : Three.Gate) (M : TM m) (U : ℕ → ℕ)
    (p : Bits) (F H : Bits → Bits) (h : ℕ) :=
  3≤h ∧ growth p F H h ∧ chronology R g gate p F H h M U ∧
  let t := h-2
  let A := (log F H p t).tests
  let r := failure F H p t
  let j := failure F H p (t+1)
  let z := failure F H p 0
  Window p A r j z ∧ ¬joint p A r j ∧
  (log F H p h).tests=j::r::A ∧ event R g gate p A r j z M U

def pairData (R g : Bits → Bits) (gate : Three.Gate) (M : TM m) (U : ℕ → ℕ)
    (p : Bits) (F H : Bits → Bits) (h i : ℕ) (T : Finset Bits)
    (c e r j : Bits) :=
  i<h-1 ∧ After.Turn p c e r e j ∧
  After.answer p c e (After.nextRow p r j c)=e ∧
  After.answer p c e (After.nextRow p r j e)=c ∧
  coexist p F H h i c e ∧
  ∃ z, let A := middle T r j
    Window p A r j z ∧ ¬joint p A r j ∧ agrees p c A ∧ agrees p e A ∧
    event R g gate p A r j z M U

theorem endgame (a : Trail.Final F H p n T) (big : 3≤n)
    (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (red : Reduction R) (run : M.ComputesInTime (output R gate) U) :
    sequence R g gate M U p F H n := by
  have pos : 0<n-2 := by omega
  have eq : n-2+2=n := by omega
  have all := timeline a built cheap red run
  obtain ⟨w,live,last⟩ := last_two a pos eq.le
  have final := (all _ pos eq.le).2.2.2.2 eq
  have back : (log F H p n).tests=(log F H p (n-2+2)).tests :=
    congrArg (fun i => (log F H p i).tests) eq.symm
  exact ⟨big,endpoint a,all,w,fun good => eq.not_lt (live.mp good),back.trans last,final⟩

theorem pair_end (a : Trail.Final F H p n T) (big : 3≤n) {i : ℕ}
    (early : i<n) (lastEq : r=failure F H p (n-1)) (row : failure F H p i=j)
    (keep : agrees p c (log F H p (n-1)).tests)
    (fault : Cube.Fault p e j) (turn : After.Turn p c e r e j)
    (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (red : Reduction R) (run : M.ComputesInTime (output R gate) U) :
    pairData R g gate M U p F H n i T c e r j := by
  have past : i<n-1 := by
    have ne : i≠n-1 := fun eq => turn.apart
      (row.symm.trans ((congrArg (failure F H p) eq).trans lastEq.symm))
    omega
  have actual : Trail.Final F H p (n-1+1) T := by
    rw [Nat.sub_add_cancel (by omega : 1≤n)]
    exact a
  have last : Alone p T c r := lastEq.symm ▸ LastStep.held actual keep
  have before : Alone p T e j :=
    ⟨row ▸ (a.rows _ early).2.1.1,fault.1,fun k m => fault.2.2 _ (a.core.typed k m)⟩
  have both := two_codes a past (lastEq ▸ last) (row.symm ▸ before)
  obtain ⟨z,w,stop,ca,ea⟩ := faces a.core (by rw [a.time];exact big) last before turn.apart.symm
  obtain ⟨p1,p2,p3,p4,_⟩ := After.cycle turn
  exact ⟨past,turn,by rw [p1,p2],by rw [p3,p4],both,z,w,stop,ca,ea,
    closed built cheap red run w stop⟩

def result (s : Supply) (G J B R S g : Bits → Bits) (gate : Three.Gate)
    (M : TM m) (U : ℕ → ℕ) (rec : Record pr mach.A l b) (h : ℕ) (T : Finset Bits)
    (a : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page mach.A l) n)
    (f : Slot (3*u) → Input n) :=
  let p := Shore.page mach.A l
  let F := pr.writer.fn
  let H := pr.reader.fn
  let c := G (Complexity.pair p (SourcePanel.lastCode pr p h))
  After.situation s G J B g gate rec h T a P f S ∧
  sequence R g gate M U p F H h ∧
  ∀ i, pairData R g gate M U p F H h (rec.atRound i) T c (rec.code i).encode
    (failure F H p (h-1)) (b.row i)

set_option maxHeartbeats 1400000 in
theorem same_page (rec : Record pr mach.A l b) (pos : 0<u) (page : b.page=Shore.page mach.A l)
    (out : Cube.Bundle.Output mach pr (Shore.page mach.A l) h T)
    (a : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page mach.A l) n)
    (f : Slot (3*u) → Input n) (previous : After.situation s G J B g gate rec h T a P f S)
    (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (red : Reduction R) (run : M.ComputesInTime (output R gate) U) :
    result s G J B R S g gate M U rec h T a P f := by
  have cb : FinalWeave.Cube.Core b.page T := by rw [page];exact out.final.core
  have high := FinalWeave.Cube.forced_size b cb
  rw [out.final.time] at high
  have many : 8≤(2:ℕ)^(3*u) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤3*u)
  have big : 3≤h := by omega
  refine ⟨previous,endgame out.final big built cheap red run,fun i => ?_⟩
  obtain ⟨base,_,_,_,_,_,_,_,_,_,slots,_⟩ := previous
  have before := (rec.before i).trans_le (Finset.card_le_card (Cube.all_cores out.final.core))
  rw [out.final.time] at before
  exact pair_end out.final big before rfl (rec.row i) base.2.1 (rec.correct i)
    (slots i).1 built cheap red run

set_option maxHeartbeats 1500000 in
theorem actual (s : Supply) :
    ∃ (G J B R S g : Bits → Bits) (gate : Three.Gate) (m d : ℕ) (M : TM m)
      (U : ℕ → ℕ) (mach : Cube.Machines) (pr : Process mach),
      R∈FP ∧ Reduction R ∧ g∈FP ∧ (∀ x, Thread.Built x (g x)) ∧ Three.ExactGate g gate ∧
      M.ComputesInTime (output R gate) U ∧ U =O (· ^ d) ∧
      ∀ L, ∃ (u l n h : ℕ) (b : Port.Board (3*u)) (rec : Record pr mach.A l b)
        (T : Finset Bits) (a : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page mach.A l) n)
        (f : Slot (3*u) → Input n),
        L≤u ∧ 0<u ∧ b.page=Shore.page mach.A l ∧ Shore.real mach.A l ∧
        a origin=rec.last ∧ Cube.Bundle.Output mach pr (Shore.page mach.A l) h T ∧
        result s G J B R S g gate M U rec h T a P f := by
  obtain ⟨R,fast,red⟩ := reduce
  obtain ⟨G,J,B,_,g,gate,mach,pr,S,_,_,_,_,_,_,_,_,fp,built,cheap,_,_,stages⟩ :=
    After.actual s
  obtain ⟨d,m,M,U,run,time⟩ := public_output fast cheap.1
  refine ⟨G,J,B,R,S,g,gate,m,d,M,U,mach,pr,fast,red,fp,built,cheap,run,time,fun L => ?_⟩
  obtain ⟨u,l,n,h,b,rec,T,a,P,f,lo,pos,page,own,axis,out,previous⟩ := stages L
  exact ⟨u,l,n,h,b,rec,T,a,P,f,lo,pos,page,own,axis,out,
    same_page rec pos page out a P f previous built cheap red run⟩

end
end FinalWeave.Parity
#print axioms FinalWeave.Parity.endgame
#print axioms FinalWeave.Parity.pair_end
#print axioms FinalWeave.Parity.same_page
#print axioms FinalWeave.Parity.actual
