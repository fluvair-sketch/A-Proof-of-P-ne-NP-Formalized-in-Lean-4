import OwnCubePair

/-! The one-defect promise can be specified by the defect itself.
A single algorithm with that interface suffices on every promised
input, simultaneously for every native core. The explicit list of
other checks is not an input of this algorithm. -/
namespace CoastlineQ.Own.Cube.Implicit
open Complexity
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p x y v c : W} {F R : W → W} {S : List W} {T : Finset W}

private def tag : Language :=
  {z | (pairSnd z).length ≤ (pairFst (pairFst z)).length^3 ∧
    (pairSnd (pairFst z)).length=Shore.width (pairFst (pairFst z)) ∧
    ¬demand (pairFst (pairFst z)) (pairSnd z) (pairSnd (pairFst z)) ∧
    Solo (pairFst (pairFst z)) (pairSnd z)}

private theorem check (collapse : P=NP) : tag∈P := by
  obtain ⟨_,h⟩ := Shore.contract
  have b : FPPred (fun z => z∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  have input := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have row := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have fee := FPPred.le UnaryFn.index ((UnaryFn.length input).pow_const 3)
  have len := FPPred.eq (UnaryFn.length row) ((uniformCompactRowLength_unary 2).comp input)
  have test := b.comp (mem_FP_pair (mem_FP_pair input pairSnd_mem_FP) row)
  exact (fee.and (len.and (test.not.and (solo_fp collapse input pairSnd_mem_FP)))).mem_P

private theorem spec : pair (pair p x) c∈tag ↔ Fault p c x := by
  simp only [tag,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨fee,size,miss,z,_,only⟩
    have h := (only x size).mp miss
    subst z
    exact ⟨fee,size,only⟩
  rintro ⟨fee,size,only⟩
  exact ⟨fee,size,(only x size).mpr rfl,x,size,only⟩

def ForEach (F : W → W) :=
  ∀ p z, (∃ c, Fault p c z) → Fault p (F (pair p z)) z

theorem choose (collapse : Complexity.P=Complexity.NP) :
    ∃ F∈FP, ForEach F := by
  obtain ⟨F,fast,right⟩ := ReturnSearch.selector collapse (Polynomial.X^3) (check collapse)
  refine ⟨F,fast,fun p z witness => spec.mp (right _ ?_).2⟩
  obtain ⟨c,f⟩ := witness
  apply mem_polyExistsLang.mpr
  refine ⟨c,?_,spec.mpr f⟩
  rw [Polynomial.eval_pow,Polynomial.eval_X]
  exact f.1.trans (Nat.pow_le_pow_left (by rw [pair_length];omega) _)

def request (p x y v : W) := pair p (pair x (pair y v))
def chooseBy (F : W → W) (p x y v : W) :=
  F (pair p (if v=x then y else x))

theorem uniform (fp : F∈FP) :
    ∃ B∈FP, ∀ p x y v, B (request p x y v)=chooseBy F p x y v := by
  let b (z : W) := pairSnd z
  let c (z : W) := pairSnd (b z)
  let H (z : W) := if pairSnd (c z)=pairFst (b z) then pairFst (c z) else pairFst (b z)
  have u : b∈FP := pairSnd_mem_FP
  have v : c∈FP := mem_FP_comp u pairSnd_mem_FP
  have eq := nativeStepWordEq_FP (mem_FP_comp v pairSnd_mem_FP) (mem_FP_comp u pairFst_mem_FP)
  have h : H∈FP := eq.ite_mem_FP (mem_FP_comp v pairFst_mem_FP) (mem_FP_comp u pairFst_mem_FP)
  refine ⟨fun z => F (pair (pairFst z) (H z)),
    mem_FP_comp (mem_FP_pair pairFst_mem_FP h) fp,fun p x y v => ?_⟩
  simp only [request,H,c,b,pairFst_pair,pairSnd_pair,chooseBy]

theorem total (f : ForEach F) (g : Fault p c x) : Fault p (F (pair p x)) x :=
  f p x ⟨_,g⟩

theorem strong (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (audit : Crossing.contest R) (left : x∈forcedSet p) (right : y∈forcedSet p)
    (ne : x≠y) (lx : x∉S) (ly : y∉S) :
    Orient.Strong p S (chooseBy F p x y) (defend R p) := by
  intro v _
  let z := if v=x then y else x
  have found : z∈forcedSet p ∧ z≠v ∧ z∉S := by
    unfold z
    split
    · next eq => exact ⟨right,fun e => ne (eq.symm.trans e.symm),ly⟩
    next e => exact ⟨left,Ne.symm e,lx⟩
  have hit : Fault p (chooseBy F p x y v) z :=
    f p z ((mandatory_iff valid no).mp (member.mp found.1))
  rw [forced_answer valid audit hit]
  have out : z∉v::S := fun h => (List.mem_cons.mp h).elim found.2.1 found.2.2
  exact ⟨⟨hit.1,fun r m => (hit.pass valid _).mpr (fun e => out (e ▸ m))⟩,hit,found.1,
    fun m => out (List.mem_toFinset.mp m)⟩

theorem on_every_core (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (audit : Crossing.contest R) (left : x∈forcedSet p) (right : y∈forcedSet p)
    (ne : x≠y) :
    ∀ T, Core p T → Orient.Strong p (rest T x y) (chooseBy F p x y) (defend R p) := by
  intro T h
  have a := pairFace h left right ne
  exact strong f valid no audit left right ne
    (fun m => ((a.keep x).mp m).2.1 rfl) (fun m => ((a.keep y).mp m).2.2 rfl)

end
end CoastlineQ.Own.Cube.Implicit
#print axioms CoastlineQ.Own.Cube.Implicit.choose
#print axioms CoastlineQ.Own.Cube.Implicit.uniform
#print axioms CoastlineQ.Own.Cube.Implicit.on_every_core
