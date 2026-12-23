import OwnWire

/-! Finite collections of reusable gates and separately chosen
conditions. Cost sums over gates actually appended. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X ι : Type} {S : Inputs X} {C D : RawCircuit} {n m : ℕ}
  {P : ι → X → Prop}

theorem batch (u : Finset ι) (h : ∀ i∈u, Calc S C n (P i))
    (well : C.TopologicallyWellFormed S.w) :
    ∃ D, More S C D (n*u.card) ∧ ∀ i∈u, Has S D (P i) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨C,by simpa using More.refl S well,by simp⟩
  | @insert i u notin ih =>
    obtain ⟨E,e,a⟩ := ih (fun j l => h j (Finset.mem_insert_of_mem l))
    obtain ⟨F,f,b⟩ := h i (Finset.mem_insert_self ..) _ _ e
    refine ⟨F,?_,?_⟩
    · rw [Finset.card_insert_of_notMem notin,Nat.mul_add,Nat.mul_one]
      exact e.trans f
    intro j l
    rcases Finset.mem_insert.mp l with rfl | v
    · exact b
    exact f.keep (a _ v)

theorem all (u : List ι) (h : ∀ i∈u, Calc S C n (P i)) :
    Calc S C ((n+1)*u.length+1) (fun x => ∀ i∈u, P i x) := by
  induction u with
  | nil =>
    apply (constant S C True).adjust (by simp)
    simp
  | cons i u ih =>
    apply ((h i (List.mem_cons_self ..)).and
      (ih (fun j m => h j (List.mem_cons_of_mem _ m)))).adjust
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one];omega
    simp

theorem interval {a b : ℕ} (v : X → ℕ) (h : ∀ j≤b, Has S C (fun x => v x≤j))
    (l : a≤b) : Calc S C 2 (fun x => a≤v x ∧ v x≤b) := by
  cases a with
  | zero =>
    apply (h _ le_rfl).calc.adjust (by decide)
    simp
  | succ a =>
    apply ((h a (by omega)).calc.neg.and (h b le_rfl).calc).adjust (by decide)
    intro x
    omega

theorem initial (S : Inputs X) : RawCircuit.TopologicallyWellFormed S.w [] :=
  fun i => Fin.elim0 i

theorem choose {Q : X → Prop} (h : Has S C Q) (b : Bool) :
    Calc S C 1 (fun x => decide (Q x)=b) := by
  cases b with
  | false =>
    apply h.calc.neg.adjust le_rfl
    simp
  | true =>
    apply h.calc.adjust (by decide)
    simp

theorem series (v : X → ℕ) (H : ℕ) (h : ∀ j<H, Has S C (fun x => v x=j))
    (wf : C.TopologicallyWellFormed S.w) :
    ∃ D, More S C D H ∧ ∀ j<H, Has S D (fun x => v x≤j) := by
  induction H with
  | zero => exact ⟨C,More.refl S wf,by simp⟩
  | succ H ih =>
    obtain ⟨D,e,a⟩ := ih (fun i l => h _ (by omega))
    have eq := e.keep (h H (by omega))
    have next : Calc S D 1 (fun x => v x≤H) := by
      cases H with
      | zero =>
        apply eq.calc.adjust (by decide)
        simp
      | succ j =>
        apply ((a j (by omega)).calc.or eq.calc).adjust le_rfl
        intro x
        omega
    obtain ⟨E,f,t⟩ := next.make e.top
    refine ⟨E,e.trans f,fun j l => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with b|rfl
    · exact f.keep (a j b)
    exact t

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.batch
#print axioms CoastlineQ.Own.Bus.series
