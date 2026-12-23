import CubeKStack

/-! For ordinary public verifiers, removing the inner witness search
while preserving every projected entry is equivalent to P=NP. The
result is uniform in the input, for each fixed verifier. No access to
an arbitrary hidden table is given. -/
namespace KnotRoundTrip.Next.Saturation.Drop.Compiled
open Complexity BarrierRoundTrip UniformStack Weave.OddCube
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

def reduced (q : Polynomial ℕ) (V : Rules) : Rules :=
  fun i j => {s | pairFst s∈polyExistsLang q (V i j)}

def empty : Guesses := fun _ _ => []
def global : Prop := ∀ (q : Polynomial ℕ) (V : Rules), publicRules V →
  ∃ H : Rules, publicRules H ∧ ∀ u : W,
    guess q H u empty = cells q V u ∧ cells q H u=cells q V u

def just_one : Prop := ∀ (q : Polynomial ℕ) (V : Rules), publicRules V →
  {u : W | output (cells q V u)=1} ∈ Complexity.P

theorem ready (e : Complexity.P=Complexity.NP) (q : Polynomial ℕ)
    {V : Rules} (v : publicRules V) : publicRules (reduced q V) := by
  intro i j
  have h : polyExistsLang q (V i j) ∈ Complexity.P := e.symm ▸ exists_bound q (v i j)
  exact mem_P_preimage pairFst_mem_FP h

theorem entry (q : Polynomial ℕ) (V : Rules) (u : W) (c : Guesses)
    (l : ∀ i j, (c i j).length≤q.eval u.length) :
    guess q (reduced q V) u c=cells q V u := by
  funext i j
  simp only [guess,bit,l,true_and,reduced,Set.mem_ofPred_eq,pairFst_pair,cells]

theorem same (q : Polynomial ℕ) (V : Rules) (u : W) :
    cells q (reduced q V) u=cells q V u := by
  obtain ⟨c,l,a⟩ := list_exists q (reduced q V) u
  exact a.symm.trans (entry q V u c l)

theorem compile (e : Complexity.P=Complexity.NP) : global := by
  intro q V v
  exact ⟨reduced q V,ready e q v,fun u => ⟨entry q V u empty (fun _ _ => Nat.zero_le _),
    same q V u⟩⟩

theorem read (g : global) : just_one := by
  intro q V v
  obtain ⟨H,h,all⟩ := g q V v
  have slot (i j : Corner) : FPPred (fun u => cells q V u i j=true) := by
    have test : FPPred (fun z => z∈H i j) := exists_decisionFn_of_mem_P (h i j)
    have look := test.comp (mem_FP_pair id_mem_FP (constFn_mem_FP []))
    apply look.of_iff
    intro u
    rw [←(all u).1]
    simp only [guess,bit,empty,List.length_nil,Nat.zero_le,true_and,decide_eq_true_iff]
    rfl
  exact (finite_test (cells q V) slot (fun M => output M=1)).mem_P

theorem recover_class (v : just_one) : Complexity.P=Complexity.NP := by
  apply Set.Subset.antisymm P_subset_NP
  intro L h
  rw [←sigma_one,SigmaP_one] at h
  obtain ⟨q,A,vA,rfl⟩ := h
  let G := KernelNormal.gate Aᶜ
  have ok : publicRules G := KernelNormal.gate_P (P_compl vA)
  have old := P_compl (v q G ok)
  have eq : polyExistsLang q A = {u : W | output (cells q G u)=1}ᶜ := by
    ext u
    change _ ↔ ¬ SecondExchange.total K15Code.f (KernelNormal.mask q Aᶜ u)=1
    rw [← ThreeBarriers.same_fold,KernelNormal.check SecondExchange.odd_k15,
      mem_polyForallLang,mem_polyExistsLang]
    simp only [Set.mem_compl_iff]
    push Not
    rfl
  exact eq.symm ▸ old

theorem equivalence : (global ↔ just_one) ∧ (just_one ↔ Complexity.P=Complexity.NP) :=
  ⟨⟨read,fun x => compile (recover_class x)⟩,⟨recover_class,fun e => read (compile e)⟩⟩

end
end KnotRoundTrip.Next.Saturation.Drop.Compiled
