import VLReorder

/-!
An FP-selectable control whose realized indexed verifier tables are
EXACTLY the 3SAT tables at EACH original bit length. On the positive
side the only change needed is a permutation inside individual clauses.
The reverse map is a single FP procedure.
-/
namespace VerifierLift.Range
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word Domain)
open VerifierLift.First (assignment Shuffled)
variable {x y : Word} {L q : ℕ}

def pick (x : Word) := if x ∈ Control.easy then Control.guess x else assignment x
def D : Language := {x | ThreeSAT.Witness x (pick x)}
def R (x w : Word) := x ∈ D ∧ ThreeSAT.Witness x w
def locally (x : Word) (w : Domain x) := R x w.val

theorem fp : pick ∈ FP := by
  have test : FPPred (fun x => x ∈ Control.easy) := exists_decisionFn_of_mem_P Control.easy_P
  exact test.ite_mem_FP Control.guess_fp First.fast

theorem fast : D ∈ P := by
  have eq : D = (fun x => pair x (pick x)) ⁻¹' pairLang ThreeSAT.Witness :=
    Set.ext fun x => (mem_pairLang_pair ThreeSAT.Witness x (pick x)).symm
  rw [eq]
  exact mem_P_preimage (mem_FP_pair id_mem_FP fp) ThreeSAT.pairLang_witness_mem_P

theorem check : pairLang R ∈ P := by
  have he : FPPred (fun x => x ∈ D) := exists_decisionFn_of_mem_P fast
  have hw : FPPred (fun x => x ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  apply FPPred.mem_P
  apply ((he.comp pairFst_mem_FP).and hw).of_iff
  intro x
  constructor
  · rintro ⟨a,φ,w,rfl,h⟩
    rw [pairFst_pair] at a
    exact ⟨φ,w,rfl,a,h⟩
  · rintro ⟨φ,w,rfl,a,h⟩
    exact ⟨by simpa only [pairFst_pair] using a,⟨φ,w,rfl,h⟩⟩

theorem contains : Control.easy ⊆ D := by
  intro x hx
  change ThreeSAT.Witness x (pick x)
  rw [pick,ite_eq_left hx]
  exact hx

theorem accepts (h : ThreeSAT.Witness x (assignment x)) : x ∈ D := by
  by_cases e : x ∈ Control.easy
  · exact contains e
  · change ThreeSAT.Witness x (pick x)
    rw [pick,ite_eq_right e]
    exact h

theorem safe : D ⊆ ThreeSAT.language :=
  fun x ok => (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,ok⟩

theorem selected (x : Word) :
    x ∈ D ↔ ∃ w, locally x w := by
  constructor
  · intro h
    have len := ThreeSAT.witness_length_le x (pick x) h
    exact ⟨⟨pick x,mem_keySet.mpr ⟨len,trivial⟩⟩,h,h⟩
  · exact fun ⟨_,h⟩ => h.1

theorem pick_valid (x : Word) : R x (pick x) ↔ x ∈ D :=
  ⟨And.left,fun h => ⟨h,h⟩⟩

theorem witness_selector : ∃ f ∈ FP, ∀ x, (∃ w, locally x w) → R x (f x) :=
  ⟨pick,fp,fun x h => (pick_valid _).mpr ((selected _).mpr h)⟩

def high (q : ℕ) : Language := {x | ∀ k, Pay (tensor (locally x)) q k → 20*q ≤ k}

theorem price (hq : 15 ≤ q) : high q = D := by
  ext x
  have p := exact_price (locally x) hq
  rw [optimum,flag,← selected] at p
  by_cases e : x ∈ D
  · rw [ite_eq_left e] at p
    exact iff_of_true (fun _ h => by have := p.2 h;omega) e
  · rw [ite_eq_right e] at p
    exact iff_of_false (fun a => by have := a _ p.1;omega) e

/-- No coordinate change at all, including the word naming a witness. -/
def Copy (x y : Word) := y.length = x.length ∧
  ∀ w : Word, R y w ↔ ThreeSAT.Witness x w

theorem shuffle_copy {φ : CNF} (legal : φ.Is3CNF) :
    ∃ ψ : CNF, ψ.Is3CNF ∧ Shuffled φ ψ ∧ Copy φ.encode ψ.encode := by
  by_cases sat : φ.encode ∈ ThreeSAT.language
  · obtain ⟨w,⟨u,e,_,ok⟩,_⟩ := (ThreeSAT.mem_language_iff_witness _).mp sat
    have same := CNF.encode_injective e
    subst u
    obtain ⟨ψ,h,lead⟩ := First.reorder ok
    obtain ⟨len,syn,_⟩ := First.invariant h
    have known := accepts (First.leader (syn.mp legal) lead)
    exact ⟨ψ,syn.mp legal,h,len.symm,fun w =>
      (and_iff_right known).trans (First.same_witness h w).symm⟩
  · have refl : Shuffled φ φ := by
      clear sat legal
      induction φ with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (.refl _) ih
    exact ⟨φ,legal,refl,rfl,fun w => ⟨And.right,fun hw =>
      (sat ((ThreeSAT.mem_language_iff_witness _).mpr ⟨w,hw⟩)).elim⟩⟩

theorem covers (x : Word) : ∃ y, Copy x y := by
  by_cases sat : x ∈ ThreeSAT.language
  · obtain ⟨φ,rfl,legal,_⟩ := sat
    obtain ⟨ψ,_,_,copy⟩ := shuffle_copy legal
    exact ⟨_,copy⟩
  · exact ⟨x,rfl,fun w => ⟨And.right,fun hw =>
      (sat ((ThreeSAT.mem_language_iff_witness _).mpr ⟨w,hw⟩)).elim⟩⟩

theorem nil_yes : ([]:Word) ∈ D :=
  accepts (First.leader (φ:=[]) (w:=[]) (by simp) (by simp [First.Leads]))

theorem invalid {n : ℕ} (hn : 0 < n) : List.replicate n true ∉ ThreeSAT.language := by
  rintro ⟨φ,eq,_,_⟩
  cases φ with
  | nil =>
    have := congrArg List.length eq
    simp [CNF.encode_nil] at this
    omega
  | cons c t =>
    have e : false ∈ List.replicate n true := by
      rw [eq,CNF.encode_cons]
      simp
    simp at e

def back (y : Word) := if y ∈ D then y else List.replicate y.length true

theorem back_fp : back ∈ FP := by
  have test : FPPred (fun x => x ∈ D) := exists_decisionFn_of_mem_P fast
  exact test.ite_mem_FP id_mem_FP (UnaryFn.length id_mem_FP).mem_FP

theorem back_copy (y : Word) : Copy (back y) y := by
  by_cases e : y ∈ D
  · simp [Copy,back,e,R]
  · have pos : 0 < y.length := by
      by_contra! no
      exact e ((List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)).symm ▸ nil_yes)
    refine ⟨by simp [back,e],fun w => iff_of_false (fun h => e h.1) ?_⟩
    rw [back,ite_eq_right e]
    exact fun h => invalid pos ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,h⟩)

theorem outputs (h : Copy x y) : x ∈ ThreeSAT.language ↔ y ∈ D := by
  rw [ThreeSAT.mem_language_iff_witness]
  exact ⟨fun ⟨w,hw⟩ => ((h.2 w).mpr hw).1,
    fun yes => ⟨_,(h.2 (pick y)).mp ((pick_valid _).mpr yes)⟩⟩

/-- Use a common third axis at length L, without casts between lists
of proofs of length bounds. All words in the family are admitted. -/
def atLength (L : ℕ) (V : Word → Word → Prop) (x : Word) :=
  tensor (fun w : Tables.Index L => V x w.val)

def family (L : ℕ) (V : Word → Word → Prop) :=
  {T | ∃ x : Word, x.length = L ∧ T = atLength L V x}

theorem identical (h : Copy x y) (L : ℕ) :
    atLength L R y = atLength L ThreeSAT.Witness x :=
  congrArg tensor (funext fun w => propext (h.2 w.val))

theorem equal_families (L : ℕ) : family L R = family L ThreeSAT.Witness := by
  ext T
  constructor
  · rintro ⟨y,len,rfl⟩
    exact ⟨back y,(back_copy y).1.symm.trans len,identical (back_copy y) L⟩
  · rintro ⟨x,len,rfl⟩
    obtain ⟨y,h⟩ := covers x
    exact ⟨y,h.1.trans len,(identical h L).symm⟩

end
end VerifierLift.Range
