import FWLoopGate
import FWLoopMax

/-! A single polynomial-time improvement map under collapse. One call
    reaches a fixed point even as a word. A fixed point need not pass
    the last check. Frozen pass sets and frozen physical states differ. -/
namespace FinalWeave.Loop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open WeftOutside (outside fits fork common)
open scoped Classical
noncomputable section
variable {p z c : Bits} {F H R : Bits → Bits} {t E n q : ℕ} {T D : Finset Bits} {A : List Bits}

open LoopMax (preserves)
open BarrierRoundTrip
variable {g G : Bits → Bits} {d : Three.Gate}

def liftSpec (G : Bits → Bits) :=
  ∀ p c : Bits, c.length≤p.length^3 →
    let v := G (Complexity.pair p c)
    LastStep.maximal p v ∧ preserves p c v ∧ G (Complexity.pair p v)=v ∧
    (LastStep.maximal p c → v=c)

theorem upgrade (collapse : Complexity.P=Complexity.NP) : ∃ G∈FP, liftSpec G := by
  obtain ⟨f,fast,works⟩ := LoopMax.uniform collapse
  let G : Bits → Bits := fun x => if LastStep.maximal (pairFst x) (pairSnd x)
      then pairSnd x else f x
  have fp : G∈FP :=
    (LoopMax.maximal_fp collapse pairFst_mem_FP pairSnd_mem_FP).ite_mem_FP pairSnd_mem_FP fast
  have stay (p c : Bits) (ok : LastStep.maximal p c) : G (Complexity.pair p c)=c := by
    simp only [G,pairFst_pair,pairSnd_pair,ite_eq_left ok]
  refine ⟨G,fp,fun p c fee => ?_⟩
  dsimp only
  by_cases top : LastStep.maximal p c
  · rw [stay _ _ top]
    exact ⟨top,fun _ _ h => h,stay _ _ top,fun _ => rfl⟩
  have e : G (Complexity.pair p c)=f (Complexity.pair p c) := by
    simp only [G,pairFst_pair,pairSnd_pair,ite_eq_right top]
  rw [e]
  obtain ⟨new,all⟩ := works p c fee
  exact ⟨new,all,stay _ _ new,fun a => (top a).elim⟩

def frozen (p c : Bits) (A : List Bits) (T : Finset Bits) (z : Bits) :=
  LastStep.maximal p c ∧ agrees p c A ∧ ¬demand p c z ∧
    (∃ r, outside p T r ∧ ¬demand p c r) ∧
    (∀ v : Bits, v.length≤p.length^3 → preserves p c v →
      agrees p v A ∧ ∀ r : Bits, r.length=Shore.width p → (demand p v r ↔ demand p c r)) ∧
    (fork p A T ↔ ∃ r, outside p T r ∧ WeftOutside.possible p A r ∧ ¬demand p c r)

theorem freeze (law : liftSpec G) (a : Trail.Final F H p (t+1) T)
    (free : failure F H p t∉Cube.forcedSet p) :
    let seed := Trail.answer F H p t
    let v := G (Complexity.pair p seed)
    preserves p seed v ∧ G (Complexity.pair p v)=v ∧
      frozen p v (log F H p t).tests T (failure F H p t) := by
  intro seed v
  have initial : agrees p seed (log F H p t).tests := (LastStep.terminal a).1
  obtain ⟨top,inc,stop,_⟩ := law p seed initial.1
  have typed := (a.prefixAt t (Nat.le_succ _)).1.typed
  have keep : agrees p v (log F H p t).tests :=
    ⟨top.1,fun r h => inc _ (typed _ h) (initial.2 _ h)⟩
  obtain ⟨_,_,_,core,_,r,h,off,bad⟩ := LastStep.two_faults a free keep
  exact ⟨inc,stop,top,keep,(LastStep.terminal a).2.2.1 _ keep,
    ⟨r,⟨core.typed _ h,off⟩,bad⟩,fun w fee sub =>
      ⟨⟨fee,fun k hk => sub _ (typed _ hk) (keep.2 _ hk)⟩,
        fun k len => ⟨top.2 _ fee sub _ len,sub _ len⟩⟩,
    (WeftOutside.exact a top keep).2⟩

theorem trade {v : Bits} (base : frozen p c A T z) (keep : agrees p v A)
    (a : Trail.Final F H p (t+1) T) (past : A=(log F H p t).tests)
    (gain : ∃ r, outside p T r ∧ ¬demand p c r ∧ demand p v r) :
    ∃ j, outside p T j ∧ demand p c j ∧ ¬demand p v j := by
  subst A
  obtain ⟨r,out,bad,pass⟩ := gain
  by_contra! none
  have inc : preserves p c v := by
    intro j len hit
    by_cases onT : j∈T
    · by_contra miss
      exact ((LastStep.held a base.2.1).2.2 j onT).mpr
        (((LastStep.held a keep).2.2 j onT).mp miss) hit
    exact none j ⟨len,onT⟩ hit
  exact bad (base.1.2 v keep.1 inc r out.1 pass)

/-- The exact cheap gate comparison, on a native panel. The coordinate i
    can be requested after the mask is supplied, so one new probe suffices
    when the anchor bit is already known. -/
theorem query {m : Cube.Machines} {s : Supply} {P : Pairs p n}
    (panel : Weft.Panel s m P z E) (built : ∀ v, Thread.Built v (g v))
    (reliable : ∀ v, Plain.sound v (g v) (d v))
    (low : ∀ v : Input E, Angle.charge g d v<3) (a i : Slot E) (x : Vec E) :
    let e := Mask.enumeration E
    Mask.value e d (e.symm i) (e.symm a) x =
      Mask.bit (Weft.probeBit panel i x) + Mask.bit (Weft.probeBit panel a x) := by
  intro e
  have yes (v : Input E) : Mask.kept d v=1 := by
    have ok : Angle.refuse d v v≠true := fun bad => (low v).not_ge (Angle.gap built v bad)
    rw [Mask.kept,Bool.eq_false_iff.mpr ok]
    rfl
  rw [Mask.exact_value built reliable,yes,yes,one_mul,one_mul,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply,Weft.probeBit,Weft.probeBit,panel.probe,panel.probe]

end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.upgrade
#print axioms FinalWeave.Loop.freeze
#print axioms FinalWeave.Loop.trade
#print axioms FinalWeave.Loop.query
