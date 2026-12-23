import CubeHeadUse
import CubeHeadOrbit

/-! A common KEEP constraint in every fixed minimal core really tests
the disagreement of two other faces. Its sensitivity is witnessed by
two well-formed short circuits agreeing on every other fact. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand agrees)
open FinalWeave.Cube (Core)
open scoped Classical
noncomputable section
variable {j pad : ℕ} {M : TM j} {x y z c : W} {T : Finset W} {C G : RawCircuit}

def fact (P : Packet) (c : W) := ∃ L : RawCircuit, c=L.encode ∧ Binary.observe L (token P)=true
theorem raw_read {P : Packet} (v : key P x) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) x =
      Binary.observe C (token P) := by
  unfold key at v
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ v]
  simp only [testTrial]
  rw [ite_eq_left (distinct P)]
  rfl

theorem code_read (v : home M pad x) :
    demand (Shore.page M pad) C.encode x ↔
      Binary.observe C (token (Select.packet M pad))=true := by
  let P := Select.packet M pad
  have ok : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  have e : testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) x =
      Binary.observe C (token P) := raw_read v
  rw [demand,Shore.applies,Shore.worker]
  simp only [ok,true_and,List.cons.injEq,and_true]
  exact (congrArg (fun t => t=true) e).to_iff

theorem answer_fact (v : home M pad x) :
    demand (Shore.page M pad) c x ↔ fact (Select.packet M pad) c := by
  constructor
  · intro yes
    obtain ⟨C,rfl⟩ := typed v yes
    exact ⟨C,rfl,(code_read v).mp yes⟩
  rintro ⟨C,rfl,read⟩
  exact (code_read v).mpr read

theorem concrete_use {P : Packet} (hit : uses P y) :
    ∃ a v, decodeTrialBits (k:=2) P.w P.state y=some (.closure 0 (viewMeta P.cfg) a v) ∧
      Staged.active P 0 (viewMeta P.cfg) a v ∧
      ∀ L : RawCircuit, NativeJoin.prior (inv P L) 0 (viewMeta P.cfg) a v=true →
        Binary.observe L (token P)=true := by
  obtain ⟨a,t,d,h,same⟩ := hit
  refine ⟨a,t,d,h,fun L good => ?_⟩
  have see := NativeJoin.heads_available good
  rw [same] at see
  exact see

theorem test_iff (M : TM j) (pad : ℕ) (C : RawCircuit) (r : W) :
    let P := Select.packet M pad
    demand (Shore.page M pad) C.encode r ↔ clears P.D P.w P.d P.cfg P.state C r := by
  have ok : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  rw [demand,Shore.applies,Shore.worker]
  simp only [ok,true_and,List.cons.injEq,and_true]
  rfl

structure Meeting (M : TM j) (pad : ℕ) (T : Finset W) (x y : W)
    (C G : RawCircuit) : Prop where
  core : Core (Shore.page M pad) T
  left : x∈T
  right : y∈T
  different : x≠y
  head : home M pad x
  edge : uses (Select.packet M pad) y
  low : sole M pad C
  high : Bare.original M pad G
  only : augmented (Select.packet M pad) C G
  initial : ¬demand (Shore.page M pad) C.encode x ∧ demand (Shore.page M pad) G.encode x
  reverse : demand (Shore.page M pad) C.encode y ∧ ¬ demand (Shore.page M pad) G.encode y

theorem find (real : Shore.real M pad) (n : 131072≤(Shore.page M pad).length) :
    ∃ C G : RawCircuit, ∀ T : Finset W, Core (Shore.page M pad) T →
      ∃ x y, Meeting M pad T x y C G := by
  let P := Select.packet M pad
  let p := Shore.page M pad
  have ready := (Select.codec M pad).fit
  have safe := Raw.start_safe (P:=P) (Shore.negative real)
  have space := Select.space M pad
  obtain ⟨C,G,wf,low,wf',low',old,fix⟩ := code_pair P ready (Shore.time_level M pad) n
  have one : sole M pad C := ⟨⟨wf,low⟩,fun r =>
    (not_congr (test_iff M pad C r)).trans (miss safe space old r)⟩
  refine ⟨C,G,fun T g => ?_⟩
  obtain ⟨x,⟨heldX,init⟩,uniqueX⟩ := unique one g
  have before := (one.2 _).mpr init
  have after : demand p G.encode x := (code_read init).mpr
    ((fix _ (fixed ..)).mpr (.inr rfl))
  have other : ∃ y∈T, ¬demand p G.encode y := by
    by_contra! all
    exact g.whole ⟨_,low',fun z m => all _ (Finset.mem_toList.mp m)⟩
  obtain ⟨y,t,fail⟩ := other
  have diff : x≠y := fun eq => fail (eq ▸ after)
  have oldy : demand p C.encode y := by
    by_contra k
    exact diff (uniqueX y ⟨t,(one.2 _).mp k⟩).symm
  have actual := first_use (P:=P) space safe ready old fix (mt (test_iff M pad G y).mpr fail)
  exact ⟨x,y,g,heldX,t,diff,init,actual,one,⟨wf',low'⟩,fix,⟨before,after⟩,oldy,fail⟩

end
end KnotRoundTrip.Next.Saturation.Head
