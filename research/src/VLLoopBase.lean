import VLUniformRange
import VLSeven

/-!
A reversible comparison inside one original source. Use exactly the
pinned candidate predicate and its all-zero fallback of length 2|x|+6.
Strict prefix with a wrap at the root versus a closed prefix.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open BarrierRoundTrip
open Thread (candidate)
open Shores (span repeated side)
open Source (Word)
variable {x a b w : Word}

def root (x : Word) := repeated x false
def live (x w : Word) := candidate x w ∧ w ≠ root x
def key (x : Word) := keySet (span x) (candidate x)
def real (x : Word) := keySet (span x) (live x)

def H (x a w : Word) := live x w ∧ (a = root x ∨ (candidate x a ∧ w < a))
def Prow (x a w : Word) := live x w ∧ candidate x a ∧ w ≤ a

theorem base (x : Word) : candidate x (root x) := Thread.fallback _
theorem key_mem : a ∈ key x ↔ candidate x a :=
  mem_keySet.trans ⟨And.right,fun h => ⟨h.1.le,h⟩⟩
theorem real_mem : a ∈ real x ↔ live x a :=
  mem_keySet.trans ⟨And.right,fun h => ⟨h.1.1.le,h⟩⟩

theorem positive (h : live x w) : side w = true ∧ Thread.verifies x w :=
  h.1.2.resolve_left h.2
theorem above (h : live x w) : root x < w :=
  Thread.preferred (Shores.repeated_side _ _) (positive h).1
    (by rw [(base x).1,span];omega)

theorem lowest (h : candidate x w) : root x ≤ w := by
  by_cases e : w = root x
  · exact e.ge
  · exact (above ⟨h,e⟩).le

theorem exists_live (x : Word) : (∃ w, live x w) ↔ x ∈ ThreeSAT.language := by
  constructor
  · rintro ⟨w,h⟩
    exact (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,(positive h).2⟩
  · intro yes
    obtain ⟨w,len,on,ok⟩ := Shores.true_address yes
    exact ⟨w,⟨len,Or.inr ⟨on,ok⟩⟩,fun e => by rw [e,root,Shores.repeated_side] at on;contradiction⟩

theorem H_base : H x (root x) w ↔ live x w :=
  ⟨And.left,fun h => ⟨h,Or.inl rfl⟩⟩

theorem P_base : ¬ Prow x (root x) w := fun h => not_lt_of_ge h.2.2 (above h.1)

theorem root_answer (x : Word) : (∃ w, H x (root x) w) ↔ x ∈ ThreeSAT.language :=
  (exists_congr (fun _ => H_base)).trans (exists_live x)

theorem public_answer (x a : Word) : (∃ w, Prow x a w) ↔ live x a := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨h.2.1,fun e => P_base (e ▸ h)⟩
  · exact fun h => ⟨a,h,h.1,le_rfl⟩

theorem explicit (h : live x a) : Prow x a a := ⟨h,h.1,le_rfl⟩

theorem live_fp {u v : Word → Word} (hu : u ∈ FP) (hv : v ∈ FP) :
    FPPred (fun z => live (u z) (v z)) :=
  (Thread.candidate_fp hu hv).and (Board.eq_fp hv
    (mem_FP_comp hu (Shores.repeated_fp false))).not

theorem hp_fp {u v t : Word → Word} (hu : u ∈ FP) (hv : v ∈ FP) (ht : t ∈ FP) :
    FPPred (fun z => H (u z) (v z) (t z)) ∧
    FPPred (fun z => Prow (u z) (v z) (t z)) := by
  have hw := live_fp hu ht
  have c := Thread.candidate_fp hu hv
  have r := Board.eq_fp hv (mem_FP_comp hu (Shores.repeated_fp false))
  have lt := Thread.leading_fp ht hv
  have eq := Board.eq_fp ht hv
  constructor
  · apply (hw.and (r.or (c.and lt))).of_iff
    intro z
    refine and_congr_right fun a => or_congr Iff.rfl (and_congr_right fun b => ?_)
    exact Thread.leading_iff _ _ (a.1.1.trans b.1.symm)
  · apply (hw.and (c.and (lt.or eq))).of_iff
    intro z
    refine and_congr_right fun a => and_congr_right fun b => ?_
    exact (or_congr (Thread.leading_iff _ _ (a.1.1.trans b.1.symm)) Iff.rfl).trans
      ⟨fun h => h.elim (fun t => t.le) (fun e => e.le),fun le => le.lt_or_eq⟩

def challenge : Language := {z | ∃ w, H (pairFst z) (pairSnd z) w}
def simple : Language := {z | ∃ w, Prow (pairFst z) (pairSnd z) w}

theorem P_simple : simple ∈ P := FPPred.mem_P
  ((live_fp pairFst_mem_FP pairSnd_mem_FP).of_iff (fun _ => (public_answer _ _).symm))

theorem FP_simple : ∃ f ∈ FP, ∀ x a, (∃ w, Prow x a w) → Prow x a (f (pair x a)) :=
  ⟨_,pairSnd_mem_FP,fun _ _ h => by rw [pairSnd_pair];exact explicit ((public_answer _ _).mp h)⟩

theorem complete : NPComplete challenge := by
  let V : Language := {z | H (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)}
  have v : V ∈ P := FPPred.mem_P (hp_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP).1
  have up : challenge ∈ NP := by
    apply mem_NP_of_poly_witness Thread.radius v
    · intro z w h
      have h' : H (pairFst z) (pairSnd z) w := by
        simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using h
      rw [h'.1.1.1,span,Thread.radius,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_C]
      have := pairFst_length_le z
      omega
    · intro z
      simp only [V,challenge,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  refine ThreeSAT.NPComplete_language.transfer up ⟨_,
    mem_FP_pair id_mem_FP (Shores.repeated_fp false),fun x => ?_⟩
  simpa only [challenge,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,id_eq,root] using
    (root_answer x).symm

/-- The witness controls the transposition. This operation requires
no decision oracle and is valid even for illegal words. -/
def turn (x a w : Word) := if a = root x then w else if a=w then root x else a

theorem twice (x a w : Word) : turn x (turn x a w) w = a := by
  by_cases h : a=root x
  · subst a
    by_cases e : w=root x <;> simp [turn,e]
  by_cases e : a=w <;> simp [turn,h,e]

theorem cell (x a w : Word) : H x a w ↔ Prow x (turn x a w) w := by
  by_cases h : live x w
  · by_cases z : a=root x
    · subst a
      simpa [turn,H_base,h] using (show H x (root x) w ↔ Prow x w w from
        iff_of_true (H_base.mpr h) (explicit h))
    · by_cases e : a=w
      · subst a
        have no : ¬ Prow x (root x) w := P_base
        simp [turn,z,no,H]
      · rw [turn,ite_eq_right z,ite_eq_right e,H,Prow,or_iff_right z]
        exact and_congr_right fun _ => and_congr_right fun _ => (lt_iff_le_and_ne.trans
          (and_iff_left (Ne.symm e)))
  · simp [H,Prow,h]

theorem turn_fp : (fun z : Word =>
    turn (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)) ∈ FP := by
  have hx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have ha := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have zero := mem_FP_comp hx (Shores.repeated_fp false)
  exact (Board.eq_fp ha zero).ite_mem_FP pairSnd_mem_FP
    ((Board.eq_fp ha pairSnd_mem_FP).ite_mem_FP zero ha)

end
end VerifierLift.Loop
