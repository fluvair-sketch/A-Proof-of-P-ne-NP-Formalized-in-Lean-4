import OwnCubeClockMix

/-! The end values refer to the original INIT and the original
terminal FORBID. The rule does not identify time remaining with
time elapsed. The obstruction survives changes of the combining
operation at every tick of the actual clock. -/
namespace CoastlineQ.Own.Cube.Mix
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Pinned (GoodAt)
open Quant
open FinalWeave.Cube
open Port PNP.Replay
open scoped Classical
noncomputable section

variable {ι : Type} {j d E t : ℕ} {A : TM j} {P : Packet} {x : Qualified A}
    {C : ι → RawCircuit} {f : Clock ι} {b : Board E} {T : Finset Bits}

theorem old_real {G : BoolInv 2 P.D.toTM.Q} (codec : Stop.Codec P)
    (room : ∃ n, metaAtMost n (viewMeta P.cfg) ∧ n+P.d<2^P.w)
    (all : ∀ r, GoodAt P G r) {z y : Cfg 1 P.D.toTM.Q} (path : P.D.toTM.reachesIn t P.cfg z)
    (step : P.D.toTM.step z=some y) {r : Bits} (dec : Slice.At P t z y r) (time : t<P.d) :
    NativeJoin.prior G t (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)=true := by
  obtain ⟨loc,head⟩ := Early.oldFits (P:=P) dec
  have fits (u : Fin 2 ⊕ Bool) :
      addressAtMost (2^P.w-1) (extendAddr (viewMeta z) (Slice.heads (viewMeta y)) u) := by
    rcases u with v|(_|_)
    · exact loc.2.2.2.2 _
    · exact head.2.2.2.2 0
    exact head.2.2.2.2 1
  apply (testAllKeep_iff _).mpr
  intro O _
  dsimp only
  split
  · rename_i valid
    exact Reach.forced codec room (fun r _ => all r) path time.le
      (P.D.toTM.state_ne_qhalt_of_step step) _ ((distinctB_correct _).mp valid) (fun _ => fits _)
  rfl

theorem vanish {r : Bits} {u : ι}
    (hit : Bare.RealAt A d t r) (bad : Fault (Shore.page A d) (C u).encode r)
    (all : ∀ z, GoodAt (Select.packet A d) (timed (Select.packet A d) f C) z) :
    ∃ a, f (t+1) a=true ∧ a u=false := by
  have miss := Chrono.miss hit bad
  obtain ⟨z,y,path,step,row⟩ := hit
  let P := Select.packet A d
  have label : decodeTrialBits (k:=2) P.w P.state r =
      some (.closure t (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)) := row
  obtain ⟨active,_,off⟩ := miss.at_time _ _ _ label
  have input := old_real (Select.codec A d) (Select.space A d) all path step row active.1
  have out := all r
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ label,Stop.transition] at out
  have accepted := out active input
  exact ⟨_,accepted,off⟩

theorem timed_loss [Fintype ι] {s : ι → Bits} {b : ι → ℕ}
    (truth : Shore.real A d) (big : 13≤(Shore.page A d).length)
    (room : Fintype.card ι≤2^((Shore.page A d).length))
    (real : ∀ i, Bare.RealAt A d (b i) (s i))
    (one : ∀ i, Fault (Shore.page A d) (C i).encode (s i))
    (localRule : PreservesTime (Select.packet A d) (Shore.page A d).length f) :
    ¬∀ r, GoodAt (Select.packet A d) (timed (Select.packet A d) f C) r := by
  intro all
  have miss := fun i => Chrono.miss (real i) (one i)
  have start := firstBit miss (Select.codec A d) (Select.space A d) all
  obtain ⟨_,_,limit⟩ := Select.space A d
  have finish := lastBit miss (Select.codec A d) ((Nat.le_add_left ..).trans_lt limit) all
  let D := (Select.packet A d).d
  let n := (Shore.page A d).length
  let h := D-n
  have size : n≤D := by
    change n≤Shore.lengthBound A d
    rw [Migrate.deadline]
    exact (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (by unfold n;omega))
  have meet (i : ι) : ∃ t≤h, ∃ a, f t a=true ∧ a i=false := by
    have gap : b i+1+n≤D := Runway.real A ⟨d,truth⟩ (b i) (s i) (real i)
    exact ⟨b i+1,Nat.le_sub_of_add_le gap,vanish (real i) (one i) all⟩
  exact Bool.false_ne_true (finish.symm.trans
    (Flow.force (law big localRule) (show h+n≤D by unfold h;omega) room meet start))

def Universal (P : Packet) (n : ℕ) (f : Clock ι) :=
  ∀ C : ι → RawCircuit, (∀ i, (C i).WellFormed (width P.w) ∧ (C i).encode.length≤n^3) →
    ∀ r, (∀ i, GoodAt P (inv P (C i)) r) → GoodAt P (timed P f C) r

theorem scheduled {f : Clock ι} (same : Universal (Select.packet A d) (Shore.page A d).length f) :
    PreservesTime (Select.packet A d) (Shore.page A d).length f := by
  intro t before
  obtain ⟨g⟩ := HornTime.make A d t before
  exact ⟨g,fun C price => same C (fun k => ⟨(price k).1,(price k).2.2⟩) g.word⟩

theorem failure_on_board (origin : Origin A x b) (big : 13≤b.page.length)
    (wide : E≤b.page.length) {f : Clock (Slot E)}
    (rule : Universal (Select.packet A x.val) b.page.length f) :
    ∃ i, ¬GoodAt (Select.packet A x.val)
      (timed (Select.packet A x.val) f b.codes) (b.row i) := by
  obtain ⟨h,_,time⟩ := Chrono.times origin
  have eq : b.page=Shore.page A x.val := origin.1
  have single (i) : Fault (Shore.page A x.val) (b.codes i).encode (b.row i) :=
    eq ▸ main_row b i
  have budget (i) : (b.codes i).WellFormed (width (Select.packet A x.val).w) ∧
      (b.codes i).encode.length≤b.page.length^3 := by
    refine ⟨?_,b.short _⟩
    change (b.codes i).WellFormed (width (Shore.span A x.val))
    rw [Shore.time_level,←eq];exact b.formed i
  have cap : Fintype.card (Slot E)≤2^b.page.length := by
    rw [Fintype.card_fin];exact Nat.pow_le_pow_right (by decide) wide
  have all := rule b.codes budget
  rw [eq] at rule big cap
  apply Classical.byContradiction
  intro fixed
  apply timed_loss x.property big cap time single (scheduled rule)
  intro r
  by_cases chosen : ∃ i, r=b.row i
  · obtain ⟨i,rfl⟩ := chosen
    exact Classical.byContradiction fun h => fixed ⟨i,h⟩
  apply all
  intro i
  exact (Block.worker A x.val _ _).mp ((single i).pass (eq ▸ b.valid) r |>.mpr
    (fun k => chosen ⟨i,k⟩))

end
end CoastlineQ.Own.Cube.Mix
#print axioms CoastlineQ.Own.Cube.Mix.timed_loss
#print axioms CoastlineQ.Own.Cube.Mix.failure_on_board
