import OwnCubeContextStep

/-! Along the real history the vector carried to the next
configuration is shared by all ordered pairs of physical addresses.
The ordered head observation can be intersected with that vector
even when target addresses coincide with either head. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Quant
open Pinned (GoodAt)
open NativeJoin (prior Old heads letters)
open scoped Classical
noncomputable section

variable {ι : Type} {f : Rule ι} {P : Packet} {n t B : ℕ}
    {x : ι → Bool} {C : ι → RawCircuit}
    {p q : Cfg 1 P.D.toTM.Q}

def atHeads (P : Packet) (C : ι → RawCircuit) (t : ℕ) (p : Cfg 1 P.D.toTM.Q) :=
  fun i => inv P (C i) t (viewMeta p) (heads (viewMeta p))
    (letters ((p.work 0).read) p.output.read)

def Carries (P : Packet) (f : Rule ι) (t : ℕ) (p : Cfg 1 P.D.toTM.Q) (a : ι → Bool) :=
  ∀ u : Addr, Function.Injective u → (∀ i, addressAtMost (2^P.w-1) (u i)) →
    sectionAt P f a t (viewMeta p) u (fun i => viewCell p (u i))=true

theorem start {s : ι → Bits} {b : ι → ℕ}
    (miss : ∀ k, Chrono.Miss P (inv P (C k)) (s k) (b k))
    (codec : Stop.Codec P) (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (all : ∀ r, GoodAt P (mix P f C) r) : Carries P f 0 P.cfg (fun _ => true) := by
  obtain ⟨B,_,big,encode⟩ := Reach.capacity codec space
  intro a inj bound
  rw [←big] at bound
  obtain ⟨r,_,dec⟩ := encode (.initial a) bound
  have read (H : BoolInv 2 P.D.toTM.Q) (ok : GoodAt P H r) :
      H 0 (viewMeta P.cfg) a (fun i => viewCell P.cfg (a i))=true := by
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,testTrial,
      ite_eq_left ((distinctB_correct _).mpr inj)] at ok
    exact ok
  have pass (i) : inv P (C i) 0 (viewMeta P.cfg) a (fun j => viewCell P.cfg (a j))=true := by
    apply read
    apply Mix.only_closure (miss i)
    rintro ⟨_,_,_,_,d⟩; rw [dec] at d; cases Option.some.inj d
  have h := read _ (all r)
  rw [mix,funext pass] at h
  exact h

private theorem plus (j : ℕ) (dir : Dir3) : moveIndex j dir≤j+1 := by
  cases dir <;> simp [moveIndex]
  omega

theorem motion (old : metaAtMost (B+t) (viewMeta p)) (step : P.D.toTM.step p=some q) :
    metaAtMost (B+(t+1)) (viewMeta q) := by
  obtain ⟨hi,hw,ho⟩ := old
  rw [(exactLocalStep step (rfl : p.input.cells=p.input.cells)).2.1]
  exact ⟨(plus _ _).trans (by omega),(plus _ _).trans (by omega),(plus _ _).trans (by omega)⟩

set_option maxHeartbeats 650000 in
theorem advance (clock : P.w=2*n+3) (large : 4096≤n)
    (capacity : B+P.d=2^P.w-1) (encode : TrialCodecCovers (k:=2) B P.d P.w P.state)
    (codec : Stop.Codec P) (law : Reliable P n f) (all : ∀ r, GoodAt P (mix P f C) r)
    (path : P.D.toTM.reachesIn t P.cfg p) (step : P.D.toTM.step p=some q) (time : t<P.d)
    (base : metaAtMost B (viewMeta P.cfg)) (old : metaAtMost (B+t) (viewMeta p))
    (current : Carries P f t p x) :
    Carries P f (t+1) q (fun i => x i && atHeads P C t p i) := by
  intro a inj bound
  have room : B+P.d<2^P.w := by have : 0<2^P.w := Nat.two_pow_pos _;omega
  have limit : P.d<2^P.w := (Nat.le_add_left ..).trans_lt room
  let m := viewMeta p
  let loc := extendAddr m a
  let v : Old := fun i => viewCell p (loc i)
  have fits (i : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (loc i) := by
    rcases i with j|(_|_)
    · exact bound _
    · exact old.2.1.trans ((Nat.add_le_add_left time.le B).trans_eq capacity)
    exact old.2.2.trans ((Nat.add_le_add_left time.le B).trans_eq capacity)
  have general : prior (sectionAt P f x) t m a v=true := by
    apply (testAllKeep_iff _).mpr
    intro u _
    dsimp only
    split
    · next e => exact current _ ((distinctB_correct _).mp e) (fun _ => fits _)
    rfl
  have go := P.D.toTM.state_ne_qhalt_of_step step
  have active : Staged.active P t m a v :=
    ⟨time,go,(distinctB_correct _).mpr inj,
      (consistentB_correct _ _).mpr (fun u j e => congrArg (viewCell p) e)⟩
  have bounded : ∀ i, addressAtMost (B+P.d) (a i) := by rw [capacity];exact bound
  obtain ⟨r,_,dec⟩ := encode (.closure t m a v) ⟨time,old,bounded⟩
  have on : f (key P t m v) (atHeads P C t p)=true := by
    have headsOk : Function.Injective (heads m) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | cases e
    have small : ∀ i, addressAtMost (2^P.w-1) (heads m i) := by
      intro i;fin_cases i
      · exact fits (.inr false)
      exact fits (.inr true)
    have yes := Reach.forced (A:=mix P f C) codec ⟨B,base,room⟩ (fun r _ => all r)
      path time.le go (heads m) headsOk small
    have clean : (fun i => viewCell p (heads m i))=letters (v (.inr false)) (v (.inr true)) := by
      funext i;fin_cases i <;> rfl
    rw [clean] at yes
    exact yes
  have hit := transmit clock large limit law dec active general on
    (z:=fun i => x i && atHeads P C t p i) (fun _ h => Bool.and_eq_true_iff.mpr h)
  obtain ⟨_,state,values⟩ := exactLocalStep step (TM.input_cells_eq_of_reachesIn path)
  have pos : viewMeta q=Staged.after P m v := state
  have eq : (fun i => viewCell q (a i))=Staged.contents P m a v := funext fun i => values _
  rw [pos,eq]
  exact hit

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.start
#print axioms CoastlineQ.Own.Cube.Context.advance
