import PinnedCheck
import KernelReturn

/-! Keeping the requested panel realizes every language of Σ₂ᴾ on
ordinary 3-SAT queries satisfying the actual observation geometry.
Allowing a different panel on precisely those queries erases all
information: every one of them has a known alternative square. -/
namespace BarrierRoundTrip.Pinned
open Complexity LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section

theorem signal (z : W) : value (input z) = 1 ↔ input z ∈ fixed := by
  rw [(reduction z).2.2,(reduction z).2.1]
  by_cases hit : z ∈ SAT.language <;> simp [hit]

theorem pinned_iff (z : W) :
    value (input z) = 1 ↔ Square 2 (Board.root (input z)) mainPanel := by
  have ok := (reduction z).1
  have test := fixed_iff (Board.root (input z))
  rw [ok.1,and_iff_left ok.2.2.1] at test
  exact (signal _).trans test

def enter (p : Polynomial ℕ) (f : W → W) (L : Language) : Language :=
  polyExistsLang p ((input ∘ f) ⁻¹' L)

def format (T : Language) := ∃ p, ∃ f ∈ FP, T = enter p f fixed

theorem sigma (T : Language) : format T ↔ T ∈ SigmaP 2 := by
  rw [show 2=1+1 by rfl,SigmaP_succ,CoLevel.pi_one]
  constructor
  · rintro ⟨p,f,fp,rfl⟩
    have use := mem_FP_comp fp input_fp
    have known : (input ∘ f) ⁻¹' fixed ∈ coNP :=
      mem_complClass.mpr (mem_NP_preimage use (mem_complClass.mp fixed_mem))
    exact ⟨p,_,known,rfl⟩
  · rintro ⟨p,S,hs,rfl⟩
    obtain ⟨f,fp,ok⟩ := SAT.NPHard_language.compl S hs
    have eq : S = (input ∘ f) ⁻¹' fixed := by
      ext x
      exact (ok x).trans (reduction (f x)).2.1.symm
    refine ⟨p,f,fp,?_⟩
    rw [enter,eq]

theorem through_value (T : Language) :
    T ∈ SigmaP 2 ↔ ∃ p : Polynomial ℕ, ∃ f ∈ FP,
      ∀ x : W, x ∈ T ↔ ∃ a : W, a.length ≤ p.eval x.length ∧
        value (input (f (pair x a))) = 1 := by
  rw [← sigma]
  constructor
  · rintro ⟨p,f,fp,rfl⟩
    exact ⟨p,f,fp,fun x => exists_congr fun a => and_congr_right fun _ =>
      (signal (f (pair x a))).symm⟩
  · rintro ⟨p,f,fp,ok⟩
    exact ⟨p,f,fp,Set.ext fun x => (ok x).trans
      (exists_congr fun a => and_congr_right fun _ => signal (f (pair x a)))⟩

theorem erase_panel (p : Polynomial ℕ) (f : W → W) :
    enter p f (Board.language 2) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  simp only [enter,mem_polyExistsLang,Set.mem_preimage,Function.comp_apply]
  refine ⟨[],Nat.zero_le _,?_⟩
  exact free_of_promise (x:=input (f (pair x []))) (reduction (f (pair x []))).1

/-- Same generator, same search addresses, same prefix bound. The only
change is whether the original certificate must be the one verified. -/
theorem comparison (T : Language) (h : T ∈ SigmaP 2) :
    ∃ p, ∃ f ∈ FP, (∀ y, promise (input (f y))) ∧
      enter p f fixed = T ∧ enter p f (Board.language 2) = Set.univ := by
  obtain ⟨p,f,fp,eq⟩ := (sigma T).mpr h
  exact ⟨p,f,fp,fun y => (reduction _).1,eq.symm,erase_panel _ _⟩

theorem compiles_iff (k : ℕ) :
    (∀ T, format T → T ≤ₚ Board.language k) ↔
    (Board.language k).Nonempty ∧ NP = coNP := by
  simp_rw [sigma]
  exact AllLevels.second_hard_iff k

theorem frozen_vs_free :
    (∀ T, format T → T ≤ₚ Board.language 2) ↔ NP = coNP := by
  rw [compiles_iff, and_iff_right (show (Board.language 2).Nonempty from
    ⟨input [],free_of_promise (reduction _).1⟩)]

end
end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.signal
#print axioms BarrierRoundTrip.Pinned.pinned_iff
#print axioms BarrierRoundTrip.Pinned.through_value
#print axioms BarrierRoundTrip.Pinned.comparison
#print axioms BarrierRoundTrip.Pinned.frozen_vs_free
