import SparseGaps

/-! Countably many fixed languages, arbitrarily late failures for
each deterministic program and every polynomial clock. The single
infinite support is chosen before any suboracle or finite edits. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT 
open BarrierRoundTrip.OracleCompile (Job Code)
open scoped Classical
noncomputable section
open OracleControl (test local_test time from_det)
open BarrierRoundTrip.Relative (fast)

theorem repair {L : Language} {p : W → Prop} (h : FPPred p) (m : ℕ)
    (g : ∀ x : W, m < x.length → (p x ↔ x∈L)) : L∈P := by
  let z := fun x : W => [decide (x∈L)]
  let f := fun x : W => if x∈window m then z x else []
  have c : f∈FP := ite_mem_finset_mem_FP _ _
  have b : FPPred (fun x : W => x.length≤m) :=
    FPPred.le (UnaryFn.length id_mem_FP) (UnaryFn.const _)
  have v := b.ite_mem_FP c h.flag_mem_FP
  have r := FPPred.getBit v (UnaryFn.const 0)
  apply FPPred.mem_P
  refine r.of_iff (q:=fun x => x∈L) fun x => ?_
  by_cases t : x.length≤m
  · simp [t,f,window,mem_keySet,z]
  simp only [ite_eq_right t]
  simpa using g x (by omega)

def mismatch (L : Language) (j : Job) (m : ℕ) (A : Language) :=
  ∃ x : W, m<x.length ∧ ¬(test j (oracle A) x=true ↔ x∈L)

theorem always {L : Language} (h : L∉P) (j : Job) (m : ℕ) :
    openAtFinite (mismatch L j m) := by
  intro F
  have p := observed (inactive (finite _ F.finite_toSet)) j (constFn_mem_FP []) id_mem_FP
  have r : mismatch L j m F := by
    by_contra z
    exact h (repair p m (fun x a => Classical.byContradiction (fun t => z ⟨x,a,t⟩)))
  obtain ⟨x,l,r⟩ := r
  refine ⟨time j x.length,fun A f => ⟨x,l,?_⟩⟩
  have eq : test j (oracle F) x=test j (oracle A) x :=
    local_test fun w e => decide_eq_decide.mpr (f w e.le)
  rwa [←eq]

def survives (L A : Language) :=
  (fast (oracle A) L ↔ L∈P) ∧ (L∉P → ∀ j m, mismatch L j m A)

def task (D : ℕ → Language) (n : ℕ) (A : Language) :=
  ∀ i (j : Job) m, Nat.pair i (Nat.pair j.number m)=n → D i∉P → mismatch (D i) j m A

theorem avoid_all (D : ℕ → Language) (n : ℕ) : openAtFinite (task D n) := by
  by_cases p : ∃ (i : ℕ) (j : Job) (m : ℕ), Nat.pair i (Nat.pair j.number m)=n ∧ D i∉P
  · obtain ⟨i,j,m,rfl,h⟩ := p
    intro F
    obtain ⟨k,r⟩ := always h j m F
    refine ⟨k,fun A f i' j' m' e _ => ?_⟩
    simp only [Nat.pair_eq_pair] at e
    obtain ⟨rfl,d,rfl⟩ := e
    rw [Job.number_injective d]
    exact r A f
  exact fun _ => ⟨0,fun _ _ i j m e u => (p ⟨i,j,m,e,u⟩).elim⟩

theorem ignore {L : Language} (h : L∈P) (A : BooleanOracle) : fast A L := by
  obtain ⟨d,r,M,T,v,b⟩ := Set.mem_iUnion.mp h
  exact ⟨r,d,M.toOracleTM,T,b,(TM.toOracleTM_decidesInTime_iff M A L T).mpr v⟩

theorem preserve (D : ℕ → Language) {S : Language} (v : S.Infinite) :
    ∃ H⊆S, H.Infinite ∧ ∀ A, small A H → ∀ i, survives (D i) A := by
  obtain ⟨H,t,p,u⟩ := simultaneous _ (avoid_all D) v
  refine ⟨H,t,p,fun A h i => ?_⟩
  have f (z : D i∉P) (j m) := u A h _ i j m rfl z
  refine ⟨⟨fun l => ?_,fun z => ignore z _⟩,f⟩
  by_contra z
  obtain ⟨j,r⟩ := from_det _ l
  obtain ⟨x,_,a⟩ := f z j 0
  exact a (r x)

theorem countable {D : Set Language} (h : D.Countable) {S : Language} (v : S.Infinite) :
    ∃ H⊆S, H.Infinite ∧ ∀ A, small A H → ∀ L∈D, survives L A := by
  by_cases p : D.Nonempty
  · obtain ⟨g,f⟩ := h.exists_eq_range p
    obtain ⟨H,l,r,c⟩ := preserve g v
    refine ⟨_,l,r,fun A a L b => ?_⟩
    rw [f] at b
    obtain ⟨i,rfl⟩ := b
    exact c _ a i
  exact ⟨S,Set.Subset.rfl,v,fun _ _ L b => (p ⟨L,b⟩).elim⟩

end
end KnotRoundTrip.Next.Sparse
