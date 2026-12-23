import KnotLink
import VLCoinExact

/-! A selected pure braid with labelled rows and columns. Each token
stands for ONE negative full twist of its two indicated components,
brought together and then separated by inverse braid paths. Only the
pair counts, linear maps, and computational quantifiers are formalized.
-/
namespace KnotRoundTrip.Obstruction
open VerifierLift VerifierLift.Known
open KnotRoundTrip.Link KnotRoundTrip.Shear
open Complexity BarrierRoundTrip
open Source (Word)
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def word (R : Orbit.Sq I) : List (I × I) :=
  (Finset.univ.filter (fun t : I × I => R t.1 t.2 ≠ 0)).toList

def read (w : List (I × I)) : Orbit.Sq I :=
  Matrix.of fun i j => -(w.count (i,j) : ℝ)

variable {f : Word → Word} {y : Word}

theorem realized (hf : correct f) (y : Word) :
    read (word (restricted f y))=restricted f y := by
  ext i j
  let d := Finset.univ.filter (fun t : Loop.SlotX y × Loop.SlotX y =>
    restricted f y t.1 t.2 ≠ 0)
  change -(d.toList.count (i,j) : ℝ) = _
  by_cases z : restricted f y i j=0
  · have no : (i,j) ∉ d.toList := by simp [d,z]
    simp [List.count_eq_zero_of_not_mem no,z]
  · have yes : (i,j) ∈ d.toList := by simp [d,z]
    have one := List.nodup_iff_count_eq_one.mp d.nodup_toList _ yes
    rw [one,(Link.order hf z).2];simp

omit [DecidableEq I] in
theorem empty_iff (R : Orbit.Sq I) : word R=[] ↔ R=0 := by
  constructor
  · intro e
    ext i j
    by_contra bad
    have m : (i,j) ∈ word R := by simpa [word] using bad
    simp [e] at m
  · intro e
    simp [e,word]

theorem equivalent (hf : correct f) (y : Word) :
    (word (restricted f y)=[] ↔ debt f y=0) ∧
    (pairing (read (word (restricted f y)))=0 ↔ YB (restricted f y)) ∧
    (pairing (read (word (restricted f y)))).rank=defectRank (restricted f y) := by
  rw [realized hf]
  exact ⟨(empty_iff _).trans (DefectBill.zero_rank _).symm,
    (vanishing hf y).2.trans (vanishing hf y).1.symm,(equal_rank hf y).1.symm⟩

/-- A first erroneous row detects a unit at the third-move residual.
It survives reduction modulo 3. No rank comparison across fields is used. -/
theorem unit_entry (hf : correct f) (bad : debt f y ≠ 0) :
    ∃ i j, restricted f y i j= -1 ∧ obstruction (restricted f y) i j= -1 := by
  let R := restricted f y
  let rows := Finset.univ.filter fun i => ∃ j, R i j ≠ 0
  have pos : rows.Nonempty := by
    by_contra no
    apply bad
    apply (DefectBill.zero_rank _).mpr
    ext i j
    exact Classical.byContradiction fun h =>
      no ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,h⟩⟩⟩
  obtain ⟨i,onRow,first⟩ := Finset.exists_min_image rows (Loop.decode y) pos
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp onRow).2
  have zero (a) : (R*R) i a=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases e : R i b=0
    · rw [e,zero_mul]
    have z : R b a=0 := Classical.byContradiction fun n =>
      not_lt_of_ge (first b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,n⟩⟩)) (Link.order hf e).1
    rw [z,mul_zero]
  have three : (R*R*R) i j=0 := by
    rw [Matrix.mul_apply]
    simp [zero]
  refine ⟨i,j,(Link.order hf hj).2,?_⟩
  rw [obstruction,Matrix.sub_apply,three,sub_zero]
  exact (Link.order hf hj).2

/-- The test is on the same P language for every program. -/
def NoLinks : Prop := ∃ f ∈ FP, correct f ∧ ∀ y, word (restricted f y)=[]
def Small : Prop := ∃ f ∈ FP, correct f ∧ ∃ q : Polynomial ℕ,
  ∀ y ∈ Anchor.visible, (pairing (restricted f y)).rank ≤ q.eval y.length
def Forced : Prop := ∀ f ∈ FP, correct f → ∃ y, ¬YB (restricted f y)

theorem exact_iff : NoLinks ↔ P=NP := by
  constructor
  · rintro ⟨g,hg,ok,zero⟩
    apply collapse hg (UnaryFn.const 1) 0
    intro x _ _
    exact Nat.lt_one_iff.mpr ((equivalent ok _).1.mp (zero _))
  · intro eq
    obtain ⟨g,hg,ok,zero⟩ := successful eq
    exact ⟨g,hg,ok,fun y => (equivalent ok _).1.mpr (zero _)⟩

theorem polynomial_iff : Small ↔ P=NP := by
  constructor
  · rintro ⟨g,hg,ok,q,low⟩
    apply collapse hg ((eval_fp q).add (UnaryFn.const 1)) 0
    intro x _ _
    have h := low (expand x) (Anchor.included _ _)
    rw [(equal_rank ok _).2] at h
    omega
  · intro eq
    obtain ⟨g,hg,ok,zero⟩ := successful eq
    exact ⟨g,hg,ok,0,fun y _ => by rw [(equal_rank ok _).2,zero];simp⟩

theorem separation : Forced ↔ P≠NP := by
  change Forced ↔ ¬P=NP
  rw [← not_congr exact_iff]
  constructor
  · rintro all ⟨g,hg,ok,emp⟩
    obtain ⟨t,h⟩ := all g hg ok
    exact h ((vanishing ok t).1.mpr ((equivalent ok t).1.mp (emp t)))
  · intro no g hg ok
    by_contra! clean
    exact no ⟨g,hg,ok,fun t => (equivalent ok t).1.mpr ((vanishing ok t).1.mp (clean t))⟩

theorem r1 : PNP.ArithmeticTransfer.SourceTransfer ↔ Forced :=
  Positive.Lap.r1_strength.trans separation.symm

theorem control :
    question ∈ P ∧ reply ∈ FP ∧ correct reply ∧
    (∀ y a, eligible y a → A y a (reply (pair y a)) ∧ B y a (reply (pair y a))) ∧
    ∀ x ∈ SAT.language, 2*2^(Anchor.count x) ≤ (pairing (restricted reply (expand x))).rank ∧
      ¬YB (restricted reply (expand x)) := by
  have ok : correct reply := fun y a h => (answer y a h).1
  refine ⟨decision,public_fp,ok,answer,fun x sat => ?_⟩
  have b := exponential (Anchor.count x) sat
  rw [(equal_rank ok _).2,(vanishing ok _).1]
  have pos : 0 < 2^(Anchor.count x) := by positivity
  exact ⟨Nat.mul_le_mul_left 2 b,ne_of_gt (pos.trans_le b)⟩

open Query

theorem family (x : Word) {m : ℕ} (D : Finset (ID m)) :
    oracle x D ∈ FP ∧ correct (oracle x D) ∧
    (pairing (restricted (oracle x D) (input x m))).rank = 2*D.card ∧
    (YB (restricted (oracle x D) (input x m)) ↔ D=∅) ∧
    (word (restricted (oracle x D) (input x m))=[] ↔ D=∅) := by
  obtain ⟨fp,ok⟩ := cost (input x m) D
  have good : correct (oracle x D) := ok
  refine ⟨fp,good,?_⟩
  rw [(equal_rank good _).2,(vanishing good _).1,(equivalent good _).1,amount,
    Finset.card_eq_zero]
  simp

def detects (p : Probe) (x : Word) (m : ℕ) :=
  ∀ D : Finset (ID m), p.votes (oracle x D) ↔ word (restricted (oracle x D) (input x m))≠[]

theorem deterministic (x : Word) (m : ℕ) :
    IsLeast {n | ∃ p : Probe, detects p x m ∧
      ∀ D : Finset (ID m), (p.asks (oracle x D)).card ≤ n} (2^m) := by
  have hit (p : Probe) : detects p x m ↔ exactOn p x m 2 := by
    unfold detects exactOn
    apply forall_congr'
    intro D
    rw [ne_eq,(family x D).2.2.2.2,amplified (le_refl 2),Finset.nonempty_iff_ne_empty]
  simp_rw [hit]
  exact Query.optimum (le_refl 2) x m

end
end KnotRoundTrip.Obstruction
