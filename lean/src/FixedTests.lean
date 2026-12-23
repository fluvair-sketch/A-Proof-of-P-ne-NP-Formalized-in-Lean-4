import RollProbe

/-! # The reverse direction of clock absorption

For each fixed complete level an arbitrary Boolean test of its signature
is a language in the library's P. We do not evaluate a variable-size
signature inventory, and we require no effectiveness of a decoder outside
the finite set of reachable reports.
-/
namespace FixedTests
open Complexity PNP PNP.TriangleSimulation LivePairs
open scoped Classical

private theorem finite_or {I : Type} (s : Finset I) (P : I → Word → Prop)
    (h : ∀ i ∈ s, FPPred (P i)) : FPPred (fun w => ∃ i ∈ s, P i w) := by
  induction s using Finset.induction_on with
  | empty =>
    have p : FPPred (fun w => w ∈ (∅ : Language)) := exists_decisionFn_of_mem_P empty_mem_P
    exact p.of_iff (fun _ => by simp)
  | @insert i s hi ih =>
    have p := h i (Finset.mem_insert_self _ _)
    have q := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact (p.or q).of_iff (fun _ => by simp)

theorem read_list (cs : List Probe) (positive : ∀ c ∈ cs, 0 < c.degree) (Q : List ℕ → Prop) :
    FPPred (fun w => Q (cs.map (fun c => c.answer w))) := by
  induction cs generalizing Q with
  | nil => exact FPPred.of_bounded_key (constFn_mem_FP []) (L:=0) (fun _ => le_rfl) (fun _ => Q [])
  | cons c cs ih =>
    have d := positive c List.mem_cons_self
    have good := fun a : ℕ => (RollProbe.probe c d (fun b => b=a)).and
      (ih (fun i h => positive i (List.mem_cons_of_mem _ h)) (fun l => Q (a::l)))
    refine (finite_or (Finset.range c.size) _ (fun i _ => good i)).of_iff ?_
    intro w
    change (∃ i ∈ Finset.range c.size, c.answer w = i ∧ Q (i :: cs.map (fun a => a.answer w))) ↔ _
    constructor
    · rintro ⟨i,_,rfl,h⟩
      exact h
    · intro h
      have bound : c.answer w < c.size :=
        (apex c.table.op (radius c.degree w) (initial c.table.seed w)).isLt
      exact ⟨_,Finset.mem_range.mpr bound,rfl,h⟩

theorem read (k : ℕ) (Q : List ℕ → Prop) : FPPred (fun w => Q (signature k w)) :=
  read_list (inventory k) (fun _ hc => (mem_inventory.mp hc).1.1) Q

theorem test_iff (L : Language) : L ∈ P ↔ ∃ k, CapturedAt k (fun w => decide (w ∈ L)) := by
  constructor
  · exact ClockBridge.captured_of_mem_P_of_sweep ClockBridge.markedSweep
  · rintro ⟨k,d,h⟩
    apply FPPred.mem_P
    exact (read k (fun t => d t = true)).of_iff fun w => by rw [h,decide_eq_true_eq]

/-- A uniform modulus for a fixed FP change of input. No truth values are
used to lift the observation, and no equality at the original level is assumed. -/
theorem modulus {f : Word → Word} (hf : f ∈ FP) (k : ℕ) :
    ∃ m, ∀ x y, signature m x = signature m y → signature k (f x) = signature k (f y) := by
  obtain ⟨L,cover⟩ := signature_finite k
  have capture (a : List ℕ) : ∃ m, CapturedAt m (fun x => decide (signature k (f x) = a)) := by
    have h : {x : Word | signature k (f x) = a} ∈ P :=
      FPPred.mem_P ((read k (fun v => v = a)).comp hf)
    obtain ⟨m,d,ok⟩ := (test_iff _).mp h
    refine ⟨m,d,fun w => ?_⟩
    rw [ok]
    exact decide_eq_decide.mpr Iff.rfl
  choose m hm using capture
  refine ⟨L.toFinset.sup m,fun x y eq => ?_⟩
  let a := signature k (f y)
  have le := Finset.le_sup (f:=m) (List.mem_toFinset.mpr (cover (f y)))
  have b := ((hm a).mono le).constant_on_types eq
  simpa [a] using b

def packed (q : Query) := pair q.1 q.2

theorem query_modulus (g : Query → Query) {f : Word → Word} (hf : f ∈ FP)
    (comm : ∀ q, packed (g q) = f (packed q)) (k : ℕ) :
    ∃ m, ∀ q p, view m q = view m p → view k (g q) = view k (g p) := by
  obtain ⟨m,h⟩ := modulus hf k
  refine ⟨m,fun q p eq => ?_⟩
  change signature k (packed (g q)) = signature k (packed (g p))
  rw [comm,comm]
  exact h _ _ eq
end FixedTests
