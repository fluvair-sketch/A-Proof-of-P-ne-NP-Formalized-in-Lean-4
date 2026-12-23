import OwnSweepExchange
import OwnSweepPairsData
import OwnSweepReal

/-! A genuine positive run protects at least one joint choice of
the physical WORK letter at every position. The actual code and
all ordered old pairs are retained in this implication. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits addressAtMost extendAddr viewCell viewMeta query)
open Quant Backward AllBack
open Tickets (Slot two)
open scoped Classical
noncomputable section

variable {j d t u h Z H B : ℕ} (A : TM j) (q : (machine A).toTM.Q)

theorem covers (M : TM j) (sign : Bool) :
    Covers (RealAuthor.sourceMachine M) (SweepReal.ctrl M sign) sign :=
  fun d _ big pos _ run halt bit i low => SweepReal.frame M d big pos run halt bit i low

def lawful (u : ℕ) (g : Γ) := (g=Γ.start ↔ u=0)

private theorem atMost (w : ℕ) (small : u<2^w) (pos : 1<2^w) (i : Slot) :
    addressAtMost (2^w-1) (extendAddr (metaAt A q u) addr i) := by
  cases i with
  | inl i => exact limit _ _
  | inr b =>
    cases b
    · exact Nat.le_sub_one_of_lt small
    exact Nat.le_sub_one_of_lt pos

theorem letters {z : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn t (Finish.checkpoint A d) z)
    (m : viewMeta z=metaAt A q u) (live : q≠(machine A).toTM.qhalt) :
    lawful u (z.work 0).read ∧
      ∀ i, viewCell z (extendAddr (metaAt A q u) addr i) = old (Shore.page A d) (z.work 0).read i := by
  have start := reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix d))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil
  have ok := (reachesIn_startInvariant path start.1 start.2.1 start.2.2).2.1 0
  have head : (z.work 0).head=u := congrArg Coast.Native.Meta.workHead m
  have state : z.state=q := congrArg Coast.Native.Meta.state m
  have out := RealOutput.page A d path (state ▸ live)
  constructor
  · constructor
    · intro isStart
      by_contra nonzero
      exact ok.read_ne_start (by omega) isStart
    intro zero
    rw [Tape.read,head,zero]
    exact ok.1
  intro i
  cases i with
  | inl i => exact congrFun (markers A path) i
  | inr b =>
    cases b
    · change (z.work 0).cells u=(z.work 0).read
      rw [Tape.read,head]
    exact out

private theorem two_inj {X : Type} {i k : X} (diff : i≠k) : Function.Injective (two i k) := by
  intro a b eq
  fin_cases a <;> fin_cases b <;> first | rfl | exact (diff eq).elim | exact (diff eq.symm).elim

theorem notBroken {C : RawCircuit} (track : Track A q d Z H) (go : q≠(machine A).toTM.qhalt)
    (pass : Contest.passes (Shore.page A d) C.encode)
    (bound : Z≤(Select.packet A d).d) (clock : H≤Z) (small : u≤H) :
    ¬Broken A q (Shore.page A d) (Z-u) u C.encode := by
  obtain ⟨z,p,m⟩ := track u small
  obtain ⟨law,matchCell⟩ := letters A q p m go
  intro bad
  obtain ⟨i,k,ne,no⟩ := bad _ law
  let loc := extendAddr (metaAt A q u) addr
  let a := two (loc i) (loc k)
  let v := old (Shore.page A d) (z.work 0).read
  obtain ⟨L,_,space⟩ := Select.space A d
  let w := (Select.packet A d).w
  have f : u<2^w := (small.trans (clock.trans bound)).trans_lt (lt_of_le_of_lt (Nat.le_add_left ..) space)
  have pos : 1<2^w := by
    change 1<2^Shore.span A d
    rw [Shore.time_level]
    exact Nat.one_lt_two_pow (by omega)
  have fit (r) : addressAtMost (2^w-1) (a r) := by
    fin_cases r
    · exact atMost A q w f pos i
    exact atMost A q w f pos k
  have oldPair : (fun r => viewCell z (a r))=two (v i) (v k) := by
    funext r
    fin_cases r
    · exact matchCell i
    exact matchCell k
  have hit := Select.terminal A d pass p ((Nat.sub_le ..).trans bound) a (two_inj ne) fit
  erw [m,oldPair] at hit
  change Binary.observe C (query (machine A) (Shore.span A d) (Z-u) (metaAt A q u)
    (two (loc i) (loc k)) (two (v i) (v k)))=true at hit
  rw [Shore.time_level] at hit
  rw [Select.absent_iff] at no
  exact Bool.false_ne_true (no.symm.trans hit)

def KeptAll (d Z H B : ℕ) :=
  ∀ C : RawCircuit, C.encode.length≤B → Contest.passes (Shore.page A d) C.encode →
    ∀ u≤H, ¬Broken A q (Shore.page A d) (Z-u) u C.encode

theorem choices (go : q≠(machine A).toTM.qhalt) (admit : KeptAll A q d Z H B)
    (C : RawCircuit) (ok : candidate (Select.packet A d) C)
    (bill : Contest.penalty (Shore.page A d).length C.encode.length≤B)
    (small : u≤H) :
    possible (Select.packet A d) (allowed C) (Z-u) (metaAt A q u) addr
      (old (Shore.page A d)) (lawful u) := by
  obtain ⟨G,cost,pass,eq⟩ := Select.lift A d C ok
  have no := admit G (cost.trans bill) pass u small
  unfold Broken at no
  dsimp only at no
  push Not at no
  obtain ⟨g,law,yes⟩ := no
  refine ⟨g,law,fun i k ne => ?_⟩
  let loc := extendAddr (metaAt A q u) addr
  let v := old (Shore.page A d) g
  have hit := yes i k ne
  rw [Select.absent_iff] at hit
  have seen := Bool.eq_true_of_not_eq_false hit
  have same := eq (Z-u) (metaAt A q u) (two (loc i) (loc k)) (two (v i) (v k)) go
  apply same.symm.trans
  change Binary.observe G (query (machine A) (Shore.span A d) (Z-u) (metaAt A q u)
    (two (loc i) (loc k)) (two (v i) (v k)))=true
  rw [Shore.time_level]
  exact seen

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.covers
#print axioms CoastlineQ.Own.Sweep.notBroken
#print axioms CoastlineQ.Own.Sweep.choices
