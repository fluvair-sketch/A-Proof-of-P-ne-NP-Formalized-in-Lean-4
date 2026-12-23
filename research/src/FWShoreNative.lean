import FWCut
import OwnCubeBlock

/-! A closure presentation of the actual Shore checker.  In contrast to
    Stop.positive, the row domain here also contains every transition
    entering the halt state.  No configuration reachability is assumed. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant
open NativeJoin (prior Old)
open Backward (view allowed see)
open scoped Classical
noncomputable section

inductive Generated (P : Packet) (S : Set Bits) : Bits → Prop
  | seed (r : Bits) (a : Addr) (ok : r ∈ rows P)
      (dec : decodeTrialBits (k:=2) P.w P.state r = some (.initial a))
      (dist : distinctB a = true) :
      Generated P S (query P.D P.w 0 (viewMeta P.cfg) a (Staged.initial P a))
  | step (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old)
      (ok : r ∈ rows P)
      (dec : decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v))
      (active : Staged.active P t m a v) (prev : prior (view P S) t m a v = true) :
      Generated P S (query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v))

def FullStep (P : Packet) (U : Set Bits) : Set Bits := {z | Generated P U z}
def FullStable (P : Packet) (U : Set Bits) := FullStep P U ⊆ U

theorem mono (P : Packet) {A B : Set Bits} (sub : A ⊆ B) :
    FullStep P A ⊆ FullStep P B := by
  intro z h
  change Generated P A z at h
  cases h with
  | seed r a ok dec dist => exact Generated.seed r a ok dec dist
  | step r t m a v ok dec active prev =>
    exact Generated.step r t m a v ok dec active
      (Origin.change_prior prev (fun _ _ hz => sub hz))

theorem bounded (P : Packet) {U : Set Bits} {z : Bits}
    (h : z∈FullStep P U) : z.length=width P.w := by
  change Generated P U z at h
  cases h <;> exact KnotRoundTrip.Next.Coast.Native.fixed _ _ _

def banned (P : Packet) : Set Bits :=
  {z | ∃ r ∈ rows P, ∃ (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink),
    decodeTrialBits (k:=2) P.w P.state r = some (.forbid t m a v) ∧
    (t ≤ P.d ∧ m.state = P.D.toTM.qhalt ∧ distinctB a=true ∧ dangerB a v=true) ∧
    z=query P.D P.w t m a v}

theorem ban_width (P : Packet) {z : Bits}
    (h : z∈banned P) : z.length=width P.w := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := h
  exact KnotRoundTrip.Next.Coast.Native.fixed _ _ _

theorem check_rows (P : Packet) (U : Set Bits) :
    (∀ r∈rows P, Cube.Pinned.GoodAt P (view P U) r) ↔
    FullStable P U ∧ Disjoint U (banned P) := by
  constructor
  · intro all
    constructor
    · intro z h
      change Generated P U z at h
      cases h with
      | seed r a ok dec dist =>
        have e := all r ok
        rw [Cube.Pinned.GoodAt,testTrialBits,dec] at e
        simp only [testTrial,ite_eq_left dist] at e
        exact (see P U _ _ _ _).mp e
      | step r t m a v ok dec active prev =>
        have e := all r ok
        rw [Cube.Pinned.GoodAt,testTrialBits,dec] at e
        exact (see P U _ _ _ _).mp ((Stop.transition _ _ _ _ _ _).mp e active prev)
    · apply Set.disjoint_left.mpr
      intro z hz ban
      obtain ⟨r,ok,t,m,a,v,dec,fires,rfl⟩ := ban
      have e := all r ok
      rw [Cube.Pinned.GoodAt,testTrialBits,dec] at e
      have yes := (see P U t m a v).mpr hz
      simp only [testTrial,ite_eq_left fires,yes] at e
      exact Bool.false_ne_true e
  rintro ⟨closed,avoid⟩ r ok
  rw [Cube.Pinned.GoodAt,testTrialBits]
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    cases z with
    | initial a =>
      simp only [testTrial]
      split
      · rename_i dist
        exact (see P U _ _ _ _).mpr (closed (Generated.seed r a ok dec dist))
      · rfl
    | closure t m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro active prev
      exact (see P U _ _ _ _).mpr (closed (Generated.step r t m a v ok dec active prev))
    | forbid t m a v =>
      simp only [testTrial]
      split
      · rename_i ff
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro yes
        exact Set.disjoint_left.mp avoid ((see P U _ _ _ _).mp yes)
          ⟨r,ok,t,m,a,v,dec,ff,rfl⟩
      rfl

theorem reads (P : Packet) (C : RawCircuit) (U : Set Bits)
    (same : ∀ z : Bits, z.length=width P.w → (z∈allowed C ↔ z∈U)) :
    inv P C = view P U := by
  rw [←Backward.encoded]
  funext t m a v
  apply Bool.eq_iff_iff.mpr
  rw [see,see]
  exact same _ (KnotRoundTrip.Next.Coast.Native.fixed _ _ _)

theorem native {k : ℕ} (A : TM k) (l : ℕ) (C : RawCircuit) (U : Set Bits)
    (wf : C.WellFormed (width (Select.packet A l).w))
    (same : ∀ z : Bits, z.length=width (Select.packet A l).w → (z∈allowed C ↔ z∈U)) :
    Crossing.Full (Shore.page A l) C.encode ↔
    FullStable (Select.packet A l) U ∧ Disjoint U (banned (Select.packet A l)) := by
  clear wf
  rw [←check_rows,←reads _ C _ same]
  constructor
  · intro h r ok
    exact (Cube.Block.worker A l C r).mp (h.2 _ (ok.trans (Shore.packet_length A l).symm))
  intro all
  exact ⟨NativeSafety.uniformCompactDomain_own A l,fun r size =>
    (Cube.Block.worker A l C r).mpr (all _ (size.trans (Shore.packet_length A l)))⟩

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.mono
#print axioms FinalWeave.ShoreGuard.bounded
#print axioms FinalWeave.ShoreGuard.ban_width
#print axioms FinalWeave.ShoreGuard.check_rows
#print axioms FinalWeave.ShoreGuard.native
