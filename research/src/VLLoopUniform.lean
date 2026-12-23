import VLLoopPermutation
import ReturnSearch

/-! Cellwise switching is in FP unconditionally. Finding one common
row instead, even only at the root, is equivalent to P = NP. Both
directions of the row permutation are obtained under collapse. -/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open BarrierRoundTrip
open Source (Word)
open Thread (candidate)

def Common := ∃ f ∈ FP, ∀ x a w, H x a w ↔ Prow x (f (pair x a)) w
def AtRoot := ∃ f ∈ FP, ∀ x w, H x (root x) w ↔ Prow x (f x) w

def Uniform :=
  ∃ f ∈ FP, ∃ g ∈ FP, ∀ x a,
    f (pair x a) = perm x a ∧ g (pair x a) = (perm x).symm a

theorem root_lower (h : AtRoot) : P=NP := by
  obtain ⟨f,fp,ok⟩ := h
  apply ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply (live_fp id_mem_FP fp).of_iff
  intro x
  exact ((public_answer _ _).symm.trans (exists_congr (fun w => (ok x w).symm))).trans
    (root_answer _)

theorem at_root (h : Common) : AtRoot := by
  obtain ⟨f,fp,ok⟩ := h
  exact ⟨_,mem_FP_comp (mem_FP_pair id_mem_FP (Shores.repeated_fp false)) fp,
    fun x w => ok x (root x) w⟩

theorem common (h : Uniform) : Common := by
  obtain ⟨f,fp,_,_,ok⟩ := h
  refine ⟨f,fp,fun x a w => ?_⟩
  rw [(ok x a).1,row]

def localEq (x a b w : Word) :=
  (candidate x a ∧ candidate x b ∧ (H x a w ↔ Prow x b w)) ∨
    (¬candidate x a ∧ b=a)

theorem local_fp {x a b w : Word → Word} (fx : x ∈ FP) (fa : a ∈ FP)
    (fb : b ∈ FP) (fw : w ∈ FP) :
    FPPred fun z => localEq (x z) (a z) (b z) (w z) := by
  have ca := Thread.candidate_fp fx fa
  have cb := Thread.candidate_fp fx fb
  have h := (hp_fp fx fa fw).1
  have p := (hp_fp fx fb fw).2
  have same := (h.and p).or (h.not.and p.not)
  apply ((ca.and (cb.and same)).or (ca.not.and (Board.eq_fp fb fa))).of_iff
  intro z
  unfold localEq
  tauto

def oriented (rev : Bool) (x a b : Word) :=
  if rev then Match x b a else Match x a b
def chosen (rev : Bool) (x a : Word) :=
  if rev then (perm x).symm a else perm x a

theorem unique (rev : Bool) (x a b : Word) :
    oriented rev x a b ↔ b = chosen rev x a := by
  have inv : Match x ((perm x).symm a) a := by
    have h := match_perm x ((perm x).symm a)
    rwa [Equiv.apply_symm_apply] at h
  cases rev
  · exact ⟨fun h => unique_out h (match_perm _ _),fun e => e.symm ▸ match_perm x a⟩
  · exact ⟨fun h => unique_in h inv,fun e => e.symm ▸ inv⟩

theorem chosen_len (rev : Bool) (x a : Word) : (chosen rev x a).length = a.length := by
  have h := (unique rev x a _).mpr rfl
  cases rev
  · exact preserves h
  · exact (preserves h).symm

def localTest (rev : Bool) (x a b w : Word) :=
  if rev then localEq x b a w else localEq x a b w

theorem all_iff (rev : Bool) (x a b : Word) :
    oriented rev x a b ↔ ∀ w : Word, w.length ≤ Shores.span x → localTest rev x a b w := by
  have aux (u v : Word) :
      Match x u v ↔ ∀ w : Word, w.length ≤ Shores.span x → localEq x u v w := by
    constructor
    · rintro (⟨a,b,h⟩|no) w _
      · exact Or.inl ⟨a,b,h w⟩
      · exact Or.inr no
    · intro all
      rcases all [] (Nat.zero_le _) with ⟨a,b,_⟩|no
      · refine Or.inl ⟨a,b,fun w => ?_⟩
        by_cases len : w.length ≤ Shores.span x
        · exact ((all w len).resolve_right (fun n => n.1 a)).2.2
        · have nw : ¬live x w := fun h => len h.1.1.le
          simp [H,Prow,nw]
      · exact Or.inr no
  cases rev
  · exact aux a b
  · exact aux b a

def tableTest (rev : Bool) : Language := {z |
  localTest rev (pairFst (pairFst (pairFst z))) (pairSnd (pairFst (pairFst z)))
    (pairSnd (pairFst z)) (pairSnd z)}

theorem table_fp (rev : Bool) : tableTest rev ∈ P := by
  have p := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have x := mem_FP_comp p pairFst_mem_FP
  have a := mem_FP_comp p pairSnd_mem_FP
  have b := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  cases rev
  · exact FPPred.mem_P (local_fp x a b pairSnd_mem_FP)
  · exact FPPred.mem_P (local_fp x b a pairSnd_mem_FP)

theorem compute (eq : P=NP) (rev : Bool) :
    ∃ f ∈ FP, ∀ x a, f (pair x a) = chosen rev x a := by
  obtain ⟨f,hf,ok⟩ := ReturnSearch.sigma_selector eq Polynomial.X Thread.radius (table_fp rev)
  refine ⟨f,hf,fun x a => ?_⟩
  have all (b : Word) (h : oriented rev x a b) (w : Word) :
      localTest rev x a b w := by
    by_cases le : w.length ≤ Shores.span x
    · exact (all_iff _ _ _ _).mp h w le
    · have nw : ¬live x w := fun k => le k.1.1.le
      have aux (u v) (p : Match x u v) : localEq x u v w := by
        rcases p with ⟨u,v,_⟩|no
        · exact Or.inl ⟨u,v,by simp [H,Prow,nw]⟩
        · exact Or.inr no
      cases rev
      · exact aux _ _ h
      · exact aux _ _ h
  have witness : pair x a ∈ polyExistsLang Polynomial.X (polyForallLang Thread.radius
      (tableTest rev)) := by
    refine ⟨chosen rev x a,by rw [chosen_len,Polynomial.eval_X,pair_length];omega,fun w _ => ?_⟩
    simpa only [tableTest,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using
      all _ ((unique _ _ _ _).mpr rfl) w
  apply (unique _ _ _ _).mp
  apply (all_iff _ _ _ _).mpr
  intro w len
  have sufficient : w.length ≤ Thread.radius.eval (pair (pair x a) (f (pair x a))).length := by
    rw [Thread.radius,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_C,pair_length,pair_length]
    unfold Shores.span at len
    omega
  simpa only [tableTest,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using
    (ok _ witness).2 w sufficient

theorem uniform_iff : Uniform ↔ P=NP := by
  refine ⟨fun h => root_lower (at_root (common h)),fun eq => ?_⟩
  obtain ⟨f,hf,go⟩ := compute eq false
  obtain ⟨g,hg,back⟩ := compute eq true
  exact ⟨f,hf,g,hg,fun x a => ⟨go x a,back x a⟩⟩

theorem bridge : (AtRoot ↔ P=NP) ∧ (Common ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬Uniform) :=
  ⟨⟨root_lower,fun eq => at_root (common (uniform_iff.mpr eq))⟩,
   ⟨fun h => root_lower (at_root h),fun eq => common (uniform_iff.mpr eq)⟩,
   Positive.Lap.r1_strength.trans (not_congr uniform_iff.symm)⟩

end
end VerifierLift.Loop
