import SparseSurvival

/-! A cover may list duplicates and words not in the reservoir.
The list is produced from the length alone, without consulting
the reservoir. Restricting each output to the prescribed length
gives the equivalent formulation by a P-printable superset. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section

def covers (R : Language) (q : W → ℕ) (f : W → W) :=
  ∀ w∈R, ∃ i < q (rule w.length), f (pair (rule w.length) (rule i))=w

def listed (R : Language) := ∃ q, UnaryFn q ∧ ∃ f∈FP, covers R q f

theorem subset {R S : Language} (p : R⊆S) (h : listed S) : listed R := by
  obtain ⟨q,t,f,a,b⟩ := h
  exact ⟨q,t,f,a,fun w u => b w (p u)⟩

theorem bounded {R : Language} (b : R.Finite) : listed R := by
  let l := b.toFinset.toList
  let g := fun t : W => (l[t.length]?).getD []
  let F := fun x => if x∈Sparse.window l.length then g x else []
  have h : F∈FP := ite_mem_finset_mem_FP g _
  refine ⟨_,UnaryFn.const l.length,_,mem_FP_comp pairSnd_mem_FP h,fun w p => ?_⟩
  have u : w∈l := Finset.mem_toList.mpr (b.mem_toFinset.mpr p)
  obtain ⟨i,t,d⟩ := List.getElem_of_mem u
  refine ⟨i,t,?_⟩
  have r : rule i∈Sparse.window l.length := mem_keySet.mpr
    ⟨by rw [rule,List.length_replicate];exact t.le,True.intro⟩
  simp only [Function.comp_apply,pairSnd_pair,F,ite_eq_left r]
  simp only [g,rule,List.length_replicate,
    List.getElem?_eq_getElem t,d,Option.getD_some]

def both (f g : W → W) (x : W) :=
  let z := pair (pairFst x) (rule ((pairSnd x).length/2))
  if (pairSnd x).length%2=0 then f z else g z

theorem both_fp {f g : W → W} (a : f∈FP) (b : g∈FP) : both f g∈FP := by
  have u := mem_FP_pair pairFst_mem_FP (UnaryFn.index.div (UnaryFn.const 2)).mem_FP
  have t := FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  exact t.ite_mem_FP (mem_FP_comp u a) (mem_FP_comp u b)

theorem union {R S : Language} (a : listed R) (b : listed S) : listed (R∪S) := by
  obtain ⟨q,m,f,c,h⟩ := a
  obtain ⟨r,n,g,d,v⟩ := b
  refine ⟨_,(UnaryFn.const 2).mul (m.add n),_,both_fp c d,fun w t => ?_⟩
  rcases t with t|t
  · obtain ⟨i,u,y⟩ := h _ t
    refine ⟨2*i,by dsimp;omega,?_⟩
    simp only [both,pairFst_pair,pairSnd_pair,rule,List.length_replicate,
      show (2*i)%2=0 by omega,ite_true,show 2*i/2=i by omega]
    exact y
  obtain ⟨i,u,y⟩ := v _ t
  refine ⟨2*i+1,by dsimp;omega,?_⟩
  simp only [both,pairFst_pair,pairSnd_pair,rule,List.length_replicate,
    ite_eq_right (show (2*i+1)%2≠0 by omega),show (2*i+1)/2=i by omega]
  exact y

theorem combine {I : Type} (s : Finset I) (R : I → Language)
    (p : ∀ i∈s, listed (R i)) : listed {w | ∃ i∈s, w∈R i} := by
  induction s using Finset.induction_on with
  | empty => simpa using bounded (Set.finite_empty (α:=W))
  | @insert i s u ih =>
    have a := ih (fun j v => p j (Finset.mem_insert_of_mem v))
    have b := union (p i (Finset.mem_insert_self _ _)) a
    apply subset _ b
    rintro w ⟨k,m,r⟩
    rcases Finset.mem_insert.mp m with rfl|z
    · exact .inl r
    exact .inr ⟨_,z,r⟩

theorem escapes {R T : Language} (p : ¬listed R) (a : listed T) (m : ℕ) :
    ∃ w∈R, m < w.length ∧ w∉T := by
  by_contra! n
  have b := union a (bounded (Sparse.window m).finite_toSet)
  apply p
  apply subset _ b
  intro w t
  rcases le_or_gt w.length m with v|v
  · exact .inr (mem_keySet.mpr ⟨v,True.intro⟩)
  exact .inl (n w t v)

end
end KnotRoundTrip.Next.Printability
