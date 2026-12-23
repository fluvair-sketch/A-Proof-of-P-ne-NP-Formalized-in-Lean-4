import DefectUniform

/-! A second release rule. The same all-ones slice for EVERY source
has exactly the same weighted arithmetic obstruction. The complete
three-port evaluator still carries the source bit. -/
namespace DefectTensor
open Complexity BarrierRoundTrip PNP.Determinant
open BarrierRoundTrip.Stars (W)
open BarrierRoundTrip.Shores (SAT3)
open scoped Classical
noncomputable section
variable {n q : ℕ}

def blank (u v w : Axis n) :=
  ∃ i, (u i = false ∧ v i = false) ∧ w i = false
def sym (p : Prop) (u v w : Axis n) := gap (hit u v w ∨ (p ∧ blank u v w))
def panel (p : Prop) (n : ℕ) : Mat n := Matrix.of fun u v => sym p u v (ones n)

theorem flat (p : Prop) (n : ℕ) : panel p n = slice False n := by
  ext u v
  simp [panel,slice,sym,T,blank,ones]

theorem visible (p : Prop) (pos : 0 < n) :
    sym p (fun _ : Fin n => false) (fun _ => false) (fun _ => false) =
      if p then 0 else 1 := by
  have nonempty : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  simp [sym,gap_eq,hit,blank]

theorem nand (u v w : Axis n) : sym False u v w = T False u v w := by
  simp [sym,T]

theorem nae (u v w : Axis n) :
    sym True u v w = 1 ↔ ∀ i, ¬(u i = v i ∧ v i = w i) := by
  simp only [sym,gap_eq,ite_eq_right_iff,zero_ne_one,true_and,hit,blank]
  constructor
  · intro h i eq
    rcases eq with ⟨e,f⟩
    cases t : w i
    · exact h (Or.inr ⟨i,by simp [e,f,t]⟩)
    · exact h (Or.inl ⟨i,by simp [e,f,t]⟩)
  · rintro h (⟨i,a⟩|⟨i,⟨a,b⟩,c⟩)
    · simp only [Bool.and_eq_true] at a
      exact h i (by simp [a.1.1,a.1.2,a.2])
    · exact h i (by simp [a,b,c])

def blankWord (z : W) := ∃ i < (pairFst z).length,
    (readAt (pairFst z) i = false ∧ readAt (pairFst (pairSnd z)) i = false) ∧
    readAt (pairSnd (pairSnd z)) i = false

theorem blank_fp : FPPred blankWord := by
  have idx := UnaryFn.length pairSnd_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have bc := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have b := mem_FP_comp bc pairFst_mem_FP
  have c := mem_FP_comp bc pairSnd_mem_FP
  have test := ((FPPred.getBit a idx).not.and (FPPred.getBit b idx).not).and
    (FPPred.getBit c idx).not
  apply (FPPred.exists_lt (UnaryFn.length pairFst_mem_FP) test).of_iff
  intro z
  simp [blankWord,readAt]

theorem blank_iff (u v w : Axis n) : blankWord (encode u v w) ↔ blank u v w := by
  simp only [blankWord,encode,pairFst_pair,pairSnd_pair,List.length_ofFn,blank]
  constructor
  · rintro ⟨i,h,p⟩
    rw [access u i h,access v i h,access w i h] at p
    exact ⟨⟨i,h⟩,p⟩
  · rintro ⟨⟨i,h⟩,p⟩
    refine ⟨i,h,?_⟩
    rw [access u i h,access v i h,access w i h]
    exact p

def language (S : Language) : Language :=
  {z | ¬(collision (pairSnd z) ∨ (pairFst z ∈ S ∧ blankWord (pairSnd z)))}

theorem encoded (S : Language) (x : W) (u v w : Axis n) :
    sym (x ∈ S) u v w = if pair x (encode u v w) ∈ language S then 1 else 0 := by
  simp only [sym,gap_eq,language,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,
    collision_iff,blank_iff,ite_not]
  by_cases h : hit u v w ∨ (x ∈ S ∧ blank u v w) <;> simp only [h, ↓reduceIte]

theorem language_iff (S : Language) : language S ∈ P ↔ S ∈ P := by
  constructor
  · intro h
    have quick : FPPred (fun z => z ∈ language S) := exists_decisionFn_of_mem_P h
    let zero : Axis 1 := fun _ => false
    have fixed := mem_FP_pair id_mem_FP (constFn_mem_FP (encode zero zero zero))
    apply FPPred.mem_P
    apply (quick.comp fixed).not.of_iff
    intro x
    simp [language,collision_iff,blank_iff,zero,hit,blank]
  · intro h
    have quick : FPPred (fun z => z ∈ S) := exists_decisionFn_of_mem_P h
    exact FPPred.mem_P ((collision_fp.comp pairSnd_mem_FP).or
      ((quick.comp pairFst_mem_FP).and (blank_fp.comp pairSnd_mem_FP))).not

/-- The actual two comparisons use the same replacement. Precision
conditions are imposed only on the two sums of errors. -/
theorem joint {α β : Type} [Fintype α] [Fintype β] (p : Prop)
    (hn : 0 < n) (hq : 4*n ≤ q) (F Z G₁ G₂ L₁ L₂ : Mat n)
    (b : α → ℕ) (a : β → ℕ) (C : α → Mat n) (D : β → Mat n)
    (hc : ∀ i, Dyadic (b i) (C i)) (hd : ∀ i, Dyadic (a i) (D i))
    (hg : Divisible q (G₁ + G₂)) (hl : ∀ i j, |(L₁ + L₂) i j| ≤ 1 / (2:ℝ)^q)
    (one : panel p n + F - Z = (∑ i, C i) + G₁ + L₁)
    (two : Z - F = (∑ j, D j) + G₂ + L₂) :
    q * 2^n ≤ (∑ i, (q+b i)*(C i).rank) + ∑ j, (q+a j)*(D j).rank := by
  have all : slice False n = (∑ i, Sum.elim C D i) + (G₁+G₂) + (L₁+L₂) := by
    have eq := congrArg₂ (· + ·) one two
    rw [sub_add_sub_cancel,add_sub_cancel_right,flat] at eq
    rw [eq,Fintype.sum_sum_type]
    dsimp only [Sum.elim_inl,Sum.elim_inr]
    ac_rfl
  have lo := lower (P:=False) id hn hq (Sum.elim b a) (Sum.elim C D)
    _ _ (by intro i; cases i with | inl i => exact hc i | inr i => exact hd i) hg hl all
  rw [Fintype.sum_sum_type] at lo
  exact lo

theorem coexistence :
    language ∅ ∈ P ∧ (language SAT3 ∈ P ↔ P = NP) ∧
    ∀ (S : Language) (x : W) n, panel (x ∈ S) n = slice False n := by
  refine ⟨(language_iff _).mpr ?_,(language_iff _).trans ?_,fun _ _ _ => flat _ _⟩
  · exact FPPred.mem_P (FPPred.const False)
  · exact ⟨fun h => SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P h,
      fun eq => eq.symm ▸ SAT.ThreeSAT.language_mem_NP⟩

end
end DefectTensor
