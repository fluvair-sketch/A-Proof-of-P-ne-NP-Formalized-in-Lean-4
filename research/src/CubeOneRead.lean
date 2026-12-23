import CubeSemanticFamily
import CubeByteControl

/-! The remaining vertex bit is genuinely visible. On one fixed page a
single read of the current challenge gives an exact reply preserving
everything outside the two exceptional classes. The read position is
computed from that page and is either 0 or 1. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own Feedback.Native FinalWeave.Cube
open scoped Classical
noncomputable section
variable {p x z r c : W} {R H F : W → W} {j pad : ℕ} {M : TM j}
variable {C : RawCircuit}

def site (z : W) := if z[0]?.getD false=true then 0 else 1
def colour (z r : W) := r[site z]?.getD false
def select (F H : W → W) (p r : W) :=
  if colour (H p) r then left F p else right F H p

theorem colour_at (z r : W) :
    colour z r=(if z[0]?.getD false=true then r[0]?.getD false else r[1]?.getD false) := by
  unfold colour site
  split <;> rfl

theorem code (f : F∈FP) (h : H∈FP) :
    (fun w => select F H (pairFst w) (pairSnd w))∈FP := by
  obtain ⟨a,b,_⟩ := cost f h
  have idx := FPPred.getBit (mem_FP_comp pairFst_mem_FP h) (UnaryFn.const 0)
  have v := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  have w := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 1)
  have flag : FPPred (fun u => colour (H (pairFst u)) (pairSnd u)=true) := by
    apply ((idx.and v).or (idx.not.and w)).of_iff
    intro u
    rw [colour_at]
    simp only [Function.comp_apply]
    split <;> simp_all
  have p := mem_FP_comp pairFst_mem_FP a
  have s := mem_FP_comp pairFst_mem_FP b
  exact flag.ite_mem_FP p s

theorem init_zero (tag : Aliases.init p x) (z : W) : colour z x=false := by
  have pair := tag.2
  cases x with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil =>
      have absurd : ([] : W)=[false] := (List.cons.inj
        (show [a]=[false,false] from pair)).2
      cases absurd
    | cons b u =>
      obtain ⟨rfl,eq⟩ := List.cons.inj (show [a,b]=[false,false] from pair)
      have val := (List.cons.inj eq).1
      subst b
      rw [colour_at]
      split <;> rfl

theorem marked (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (fault : Cube.Fault p c z) : colour z z=true := by
  have inside : z∈CoastlineQ.Own.Cube.forcedSet p :=
    CoastlineQ.Own.Cube.member.mpr (Cube.compulsory fault)
  have notInit : ¬Aliases.init p z := fun tag => Cube.init_outside valid no tag inside
  have size := fault.2.1
  have bound : 2≤z.length := by
    rw [size,Crossing.dim valid]
    unfold Coast.Native.trialBitLength
    omega
  rw [colour_at]
  cases z with
  | nil => simp at bound
  | cons a t =>
    cases t with
    | nil => simp at bound
    | cons b v =>
      cases a <;> cases b
      · exact (notInit ⟨size,rfl⟩).elim
      all_goals rfl

theorem missed (front : Head.sole M pad C)
    (a : allows (Shore.page M pad) (Head.automatic (Shore.page M pad)) c)
    (width : r.length=Shore.width (Shore.page M pad))
    (no : ¬demand (Shore.page M pad) c r) : Head.home M pad r := by
  have link := a.2 r width no
  exact (front.2 r).mp (mt (link C.encode front.1.2).mpr
    ((front.2 _).mpr (Head.actual M pad)))

theorem dispatch (front : Head.sole M pad C)
    (no : Shore.page M pad∉Shore.Q) (o : Orbit (Shore.page M pad) F H R)
    (audit : Crossing.contest R) :
    let p := Shore.page M pad
    let z := H p
    let a := select F H p
    answers p (Head.automatic p) z a ∧
     (∀ r, colour z (step p a R r)= !(colour z r)) ∧
     (∀ r, a (step p a R r)≠a r) ∧ ¬∃ c, Byte.serves p (fun _ => c) := by
  let p := Shore.page M pad
  have dom : p∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  have mark := marked dom no o.high
  have held : answers p (Head.automatic p) (H p) (select F H p) := by
    intro r len
    rw [select]
    split
    · rename_i on
      refine ⟨⟨o.low.1,fun y v g => .inl (o.low.2 _ v g)⟩,?_⟩
      by_contra fail
      have g := init_zero (Head.spelling (missed front o.low len fail)).1 (H p)
      exact Bool.false_ne_true (g.symm.trans on)
    rename_i off
    refine ⟨⟨o.high.1,fun y v g => .inr ?_⟩,?_⟩
    · rw [(o.high.2.2 _ v).mp g]
      exact refl _ _
    exact Classical.byContradiction fun g => off (((o.high.2.2 r len).mp g).symm ▸ mark)
  have flip (r : W) :
      colour (H p) (step p (select F H p) R r)= !(colour (H p) r) := by
    rw [step,select]
    split
    · rename_i on
      have issue := (audit p dom _).mp
        (fun a => no ((Shore.original _).mpr ⟨dom,_,o.low.1,a⟩))
      have bad := missed front o.low issue.1 issue.2
      rw [on]
      exact init_zero (Head.spelling bad).1 _
    rename_i off
    rw [Cube.forced_answer dom audit o.high,mark,Bool.eq_false_iff.mpr off];rfl
  refine ⟨held,flip,fun r eq => ?_,mt (Byte.zero M pad).mp no⟩
  let v := step p (select F H p) R r
  have fixed : step p (select F H p) R v=v := congrArg (defend R p) eq
  have absurd := flip v
  rw [fixed] at absurd
  exact (by decide : ∀ b : Bool, b≠(!b)) _ absurd

end
end KnotRoundTrip.Next.Saturation.Semantic
