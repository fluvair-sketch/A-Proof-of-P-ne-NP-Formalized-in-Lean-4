import VLKnownAnchors

/-! The P versus NP equivalence persists when both witness problems
have a common, unconditional FP solution on every selected row. -/
namespace VerifierLift.Known
noncomputable section
open scoped Classical
open Complexity
open Source (Word)
open Anchor (count count_fp)
open Loop (baseCost precision)
variable {f : Word → Word} {n : Word → ℕ}

def expand (x : Word) := Anchor.board (count x+1) x
theorem expand_fp : expand ∈ FP := Anchor.board_fp id_mem_FP (count_fp.add (UnaryFn.const 1))

def trial (f : Word → Word) (z : Word) :=
  let x := pairFst z
  Anchor.hit f (count x+1) x (true::Nat.toBitsLE (count x) (pairSnd z).length)

theorem trial_fp (hf : f ∈ FP) : FPPred (trial f) := by
  have size := count_fp.comp pairFst_mem_FP
  have word := mem_FP_comp pairFst_mem_FP expand_fp
  have tag := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (toBitsLE_mem_FP size UnaryFn.index)
  have probe := Anchor.anchor_fp word tag
  have action := mem_FP_comp (mem_FP_pair word probe) hf
  exact Anchor.hidden_fp (size.add (UnaryFn.const 1)) word action

def scan (f : Word → Word) (n : Word → ℕ) (x : Word) :=
  ∃ i < n x, Anchor.hit f (count x+1) x (true::Nat.toBitsLE (count x) i)

theorem scan_fp (hf : f ∈ FP) (hn : UnaryFn n) : FPPred (scan f n) := by
  apply (FPPred.exists_lt hn (trial_fp hf)).of_iff
  intro z
  simp only [scan,trial,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem collapse (hf : f ∈ FP) (hn : UnaryFn n) (N : ℕ)
    (enough : ∀ x : Word, N ≤ x.length → x ∈ SAT.language → debt f (expand x)<n x) :
    P=NP := by
  obtain ⟨B,space⟩ := Anchor.reserve hn
  let L := N+B
  have short := FPPred.lt (UnaryFn.length id_mem_FP) (UnaryFn.const L)
  have key := FPPred.of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const L))
    (L:=L) (fun _ => List.length_take_le _ _) (fun v => v ∈ SAT.language)
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply ((short.and key).or (scan_fp hf hn)).of_iff
  intro x
  change (x.length<L ∧ x.take L ∈ SAT.language ∨ scan f n x) ↔ x ∈ SAT.language
  constructor
  · rintro (⟨small,h⟩|⟨_,_,hit⟩)
    · rwa [List.take_of_length_le small.le] at h
    · exact Anchor.sound hit
  · intro sat
    by_cases tiny : x.length<L
    · exact Or.inl ⟨tiny,by rwa [List.take_of_length_le tiny.le]⟩
    · unfold L at tiny
      exact Or.inr (some_hit f sat (enough x (by omega) sat) (space x (by omega)))

theorem eval_fp (q : Polynomial ℕ) :
    UnaryFn (fun x => q.eval (expand x).length) := by
  apply (UnaryFn.length (polyRulerFn_mem_FP q expand_fp)).of_eq
  exact fun _ => polyRuler_length _ _

def correct (f : Word → Word) := ∀ y a, eligible y a → A y a (f (pair y a))

/-- Each allowed proposal may be required to be a real solution.
The *upper* asks only for a polynomial additive slack. -/
def Bounded : Prop :=
  ∃ f ∈ FP, correct f ∧ ∃ p : Polynomial ℕ, ∀ y ∈ Anchor.visible,
    ∃ u : Joint (panel f y), u.precise (precision y) ∧
      u.cost (precision y) ≤ precision y*(baseCost y + p.eval y.length)

/-- The obstruction includes arbitrary programs, not just permutations
or ones that return valid witnesses. -/
def Excess : Prop :=
  ∀ f ∈ FP, ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ x : Word, N ≤ x.length ∧
    x ∈ SAT.language ∧ N ≤ (expand x).length ∧ expand x ∈ Anchor.visible ∧
    (∀ k, Width (panel f (expand x)) k →
      baseCost (expand x)+p.eval (expand x).length < k) ∧
    (∀ u : Joint (panel f (expand x)), u.precise (precision (expand x)) →
      precision (expand x)*(baseCost (expand x)+p.eval (expand x).length) <
        u.cost (precision (expand x)))

theorem successful (eq : P=NP) : ∃ f ∈ FP, correct f ∧ ∀ y, debt f y=0 := by
  obtain ⟨f,hf,ok⟩ := Loop.bridge.2.1.mpr eq
  refine ⟨f,hf,fun y a h => ⟨h,?_⟩,fun y => zero ((Loop.zero_debt f y).mpr
    (fun a _ => ok y a))⟩
  have pass := (ok y a _).mp h.2
  exact (ok y a _).mpr (Loop.explicit ((Loop.public_answer _ _).mp ⟨_,pass⟩))

theorem bounded_of_eq (eq : P=NP) : Bounded := by
  obtain ⟨f,hf,c,all⟩ := successful eq
  refine ⟨f,hf,c,0,fun y _ => ?_⟩
  obtain ⟨u,ok,e⟩ := (values f y).2.2.1
  exact ⟨u,ok,by rw [e,all,Polynomial.eval_zero]⟩

theorem large (sep : P≠NP) : Excess := by
  intro f hf p N
  have h : ∃ x : Word, N+1≤x.length ∧ x ∈ SAT.language ∧
      p.eval (expand x).length < debt f (expand x) := by
    by_contra! no
    exact sep (collapse hf ((eval_fp p).add (UnaryFn.const 1)) (N+1)
      (fun x large sat => Nat.lt_succ_of_le (no x large sat)))
  obtain ⟨x,large,sat,big⟩ := h
  have lim := Anchor.ample (count x+1) x
  have sz : N≤(expand x).length := by
    have a : x.length≤count x := Nat.le_mul_of_pos_right _ (by omega)
    unfold expand
    omega
  have e := values f (expand x)
  refine ⟨x,by omega,sat,sz,Anchor.included _ _,fun k width => ?_,fun u good => ?_⟩
  · exact lt_of_lt_of_le (Nat.add_lt_add_left big _) (e.2.1.2 width)
  · have lo := e.2.2.2 (show Pay _ _ (u.cost (precision (expand x))) from ⟨u,good,rfl⟩)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left big _)
      (by unfold precision;omega)) lo

theorem exclusive (low : Bounded) (high : Excess) : False := by
  obtain ⟨f,hf,_,p,h⟩ := low
  obtain ⟨x,_,_,_,ok,_,no⟩ := high f hf p 0
  obtain ⟨u,acc,c⟩ := h _ ok
  exact not_lt_of_ge c (no u acc)

theorem bounded_iff : Bounded ↔ P=NP :=
  ⟨fun h => Classical.byContradiction (fun no => exclusive h (large no)),bounded_of_eq⟩

theorem excess_iff : Excess ↔ P≠NP :=
  ⟨fun high eq => exclusive (bounded_of_eq eq) high,large⟩

theorem result :
    question ∈ P ∧ reply ∈ FP ∧ correct reply ∧
    (∀ y a, eligible y a → A y a (reply (pair y a)) ∧ B y a (reply (pair y a))) ∧
    (∀ y a, optimum (A y a) = optimum (B y a)) ∧
    (∀ x ∈ SAT.language, 2^count x ≤ debt reply (expand x)) ∧
    (Bounded ↔ P=NP) ∧ (Excess ↔ P≠NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ Excess) :=
  ⟨decision,public_fp,fun y a h => (answer y a h).1,answer,
    fun y a => (common_width y a).1,fun _ h => exponential _ h,bounded_iff,
    excess_iff,BarrierRoundTrip.Positive.Lap.r1_strength.trans excess_iff.symm⟩

end
end VerifierLift.Known
