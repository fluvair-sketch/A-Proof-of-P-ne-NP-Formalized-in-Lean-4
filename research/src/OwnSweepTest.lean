import OwnSweepPoint
import OwnSweepPairs
import OwnSweepCheck

/-! One existential binary position can refute any proposed family.
On the tagged pages, the original universal KEEP tests are retained,
and every admissible position is tested at the right time. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant Backward AllBack
open scoped Classical
noncomputable section

variable {j d Z H B : ℕ} (A : TM j) (q : (machine A).toTM.Q)

def Label (d Z H : ℕ) :=
  ∃ D s mask y, Shore.page A d=pair (Cylinder.desc A)
    (Menu.payload A D s mask (label Z H q.val y))

theorem break_iff {c : Bits} (tag : Label A q d Z H) (width : 2≤(Shore.page A d).length)
    (fit : Z<2^(2*(Shore.page A d).length+3)) (clock : H≤Z) :
    (∃ r : Bits, r.length≤8*((Shore.page A d).length+1) ∧ Bad (pair c (pair (Shore.page A d) r))) ↔
      ∃ u≤H, Broken A q (Shore.page A d) (Z-u) u c := by
  obtain ⟨D,s,mask,y,w⟩ := tag
  constructor
  · rintro ⟨r,_,hit⟩
    obtain ⟨yes,fail⟩ := (bad A D s mask Z H q y c r w).mp hit
    obtain ⟨eq,low⟩ := (valid A D s mask Z H q y r w).mp yes
    refine ⟨_,low,?_⟩
    rw [show Z-Nat.fromBits (pairSnd r)=Nat.fromBits (pairFst r) by omega]
    exact fail
  rintro ⟨u,small,fail⟩
  let p := Shore.page A d
  let width₀ := 2*p.length+3
  let r := pair (Nat.toBits width₀ (Z-u)) (Nat.toBits width₀ u)
  have lo := small.trans clock
  have left : Z-u<2^width₀ := (Nat.sub_le ..).trans_lt fit
  have right : u<2^width₀ := lo.trans_lt fit
  refine ⟨r,?_,(bad A D s mask Z H q y c r w).mpr ?_⟩
  · rw [show r = pair _ _ from rfl,pair_length,Nat.length_toBits,Nat.length_toBits]
    unfold width₀ p
    omega
  rw [valid A D s mask Z H q y r w]
  unfold r
  rw [pairFst_pair,pairSnd_pair,Nat.fromBits_toBits left,Nat.fromBits_toBits right]
  exact ⟨⟨Nat.sub_add_cancel lo,small⟩,fail⟩

theorem page_size (d : ℕ) : 2≤(Shore.page A d).length := by
  rw [Contest.total]
  omega

theorem fits_clock (bound : Z≤(Select.packet A d).d) :
    Z<2^(2*(Shore.page A d).length+3) := by
  rw [Contest.deadline] at bound
  exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem impossible (track : Track A q d Z H) (go : q≠(machine A).toTM.qhalt)
    (tag : Label A q d Z H) (bound : Z≤(Select.packet A d).d) (clock : H≤Z) :
    ¬jobWith Bad B (Shore.page A d) := by
  rintro ⟨_,c,_,pass,hit⟩
  obtain ⟨G,rfl⟩ := Select.extract A d c pass
  obtain ⟨u,lo,test⟩ := (break_iff A q tag (page_size A d) (fits_clock A bound) clock).mp hit
  exact notBroken A q track go pass bound clock lo test

theorem all (no : ¬jobWith Bad B (Shore.page A d))
    (tag : Label A q d Z H) (bound : Z≤(Select.packet A d).d) (clock : H≤Z) :
    KeptAll A q d Z H B := by
  intro C low pass u small fail
  have hit := (break_iff A q (c:=C.encode) tag (page_size A d) (fits_clock A bound) clock).mpr
    ⟨u,small,fail⟩
  exact no ⟨NativeSafety.uniformCompactDomain_own A d,C.encode,low,pass,hit⟩

def question (L : ℕ → ℕ) : Language :=
  Menu.question L ∪ {p | jobWith Bad (L p.length) p}

def expanded : Language := Menu.expanded ∪ {z | jobWith Bad z.length (pairFst z)}

theorem easy (eq : Complexity.P=Complexity.NP) : expanded∈Complexity.P :=
  P_union (Menu.easy eq)
    (NativeSafety.compact_SigmaP_two_in_P_under_collapse eq (paddedWith Bad Bad_fp))

theorem cast (c : ℕ) :
    {p | Expand.page c p∈expanded}=question (Contest.allowance c) := by
  have e : {p | Expand.page c p∈expanded}=
      {p | Expand.page c p∈Menu.expanded} ∪
      {p | jobWith Bad (Expand.page c p).length (pairFst (Expand.page c p))} := rfl
  rw [e,Menu.cast,question]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq,Expand.size,Expand.left,Contest.allowance]

theorem choose (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (M : TM j) (T : ℕ → ℕ) (c : ℕ), 0<c ∧
      Pace.Exact (question (Contest.allowance c)) (RealAuthor.sourceMachine M) T ∧ Growth.modest T := by
  obtain ⟨K,B,pos,alg⟩ := Menu.normalized (easy eq)
  let c := 256*K
  have p : 0<c := by unfold c;omega
  obtain ⟨k,M,t,limit,run⟩ := alg c p
  rw [cast] at run
  let T := fun n => t n+4
  have bound (n : ℕ) : T n≤(B+4)*(n+2)^K*2^(K*(n/c)) := by
    have old := limit n
    have wide : 1≤(n+2)^K*2^(K*(n/c)) := by change 0<_;positivity
    unfold T
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4]
    omega
  exact ⟨k,M,T,c,p,Publish.publish run,Growth.expand pos (le_refl (256*K)) bound⟩

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.break_iff
#print axioms CoastlineQ.Own.Sweep.impossible
#print axioms CoastlineQ.Own.Sweep.all
#print axioms CoastlineQ.Own.Sweep.choose
