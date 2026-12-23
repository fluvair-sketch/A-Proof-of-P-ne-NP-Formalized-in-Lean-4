import FullAccess

/-! The same hidden spike will serve the old K15 panel and the open
matching. A query can evaluate it times an arbitrary multiplier, which
may depend on the hidden word and the label. At a zero of the spike,
the product is independent of both. Work between queries is unrestricted. -/
namespace BarrierRoundTrip.Joint
open Complexity OracleCompile
open MvPolynomial
open ProjectedDensity (Witness)
open ExtensionBound (Probe Spike)
open scoped Classical
noncomputable section

abbrev W := List Bool

structure Slice {ι : Type} (K : ι → Type) [∀ i, Field (K i)] (n : ℕ) where
  bit : Bool
  key : Witness n
  spike : ∀ i, MvPolynomial (Fin n) (K i)
  valid : ∀ i, Spike key (spike i)

abbrev Data {ι : Type} (K : ι → Type) [∀ i, Field (K i)] := ∀ n, Slice K n

inductive Request {ι : Type} (K : ι → Type)
  | constant (b : Bool)
  | probe (n : ℕ) (i : ι) (point : Fin n → K i)
      (mask : Bool → Witness n → K i) (extract : K i → Bool)

abbrev Port {ι : Type} (K : ι → Type) := W → Request K

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)] {r k : ℕ}

def panels (A : Data K) : OracleDiagonal.Oracle K := fun n =>
  ⟨(A n).bit,(A n).key,fun i => HiddenPanel.lift (A n).bit ((A n).spike i),
    fun i => HiddenPanel.lift_extends _ ((A n).valid i)⟩

def answer (A : Data K) : Request K → Bool
  | .constant b => b
  | .probe n i v f g => g (f (A n).bit (A n).key * eval v ((A n).spike i))

def read (D : Port K) (A : Data K) : BooleanOracle := fun w => answer A (D w)

def goal (A : Data K) : Language := Relative.target (panels A)

def silent (A B : Data K) (n m : ℕ) (Q : Finset (Probe K (Fin n))) :=
  (∀ j ≤ m, j ≠ n → B j = A j) ∧ ∀ v ∈ Q, eval v.2 ((B n).spike v.1) = 0

private theorem one (A : Data K) (n : ℕ) (q : Request K) :
    ∃ (b : Bool) (m : ℕ) (Q : Finset (Probe K (Fin n))), Q.card ≤ 1 ∧
      ∀ B, silent A B n m Q → answer B q = b := by
  cases q with
  | constant b => exact ⟨b,0,∅,by simp,fun _ _ => rfl⟩
  | probe j i v f g =>
    by_cases same : j=n
    · subst j
      refine ⟨g 0,0,{⟨i,v⟩},by simp,fun B ok => ?_⟩
      have zero : eval v ((B n).spike i) = 0 := ok.2 _ (Finset.mem_singleton_self _)
      rw [answer,zero,mul_zero]
    · refine ⟨answer A (.probe j i v f g),j,∅,by simp,fun B ok => ?_⟩
      rw [answer,answer,ok.1 j le_rfl same]

def execute (O : BooleanOracle) (M : Code r k) :
    ℕ → OracleCfg r (Fin k) → Bool
  | 0, x => decide (x.output.cells 1 = Γ.one)
  | t+1, x => execute O M t (M.advance x (O x.query.oracleQuery))

omit [∀ i, Field (K i)] in
theorem valid_run {r : ℕ} {M : OracleTM r} (O : BooleanOracle) (e : M.Q ≃ Fin k)
    (x : W) (t : ℕ) (v : Prop) (ok : CorrectAt M O x t v) :
    execute O (encode M e) t (OracleCfg.init (encode M e).start x) = true ↔ v := by
  have sim {C D : OracleCfg r M.Q} {steps t : ℕ}
      (run : M.reachesIn O steps C D) (stop : M.halted D) (le : steps ≤ t) :
      execute O (encode M e) t (renameCfg e C) = decide (D.output.cells 1 = Γ.one) := by
    induction run generalizing t with
    | zero =>
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [execute,halt_code e stop]
        exact ih (Nat.zero_le _)
    | step h _ ih =>
      cases t with
      | zero => omega
      | succ t =>
        rw [execute]
        exact (congrArg (execute O (encode M e) t) (step_code e h)).trans
          (ih stop (Nat.le_of_succ_le_succ le))
  obtain ⟨cfg,time,le,run,stop,yes,no⟩ := ok
  rw [init_code,sim run stop le,decide_eq_true_eq]
  refine ⟨fun h => ?_,yes⟩
  by_contra bad
  rw [no bad] at h
  contradiction

/-- The interaction fixing the current clocked output requests at most
one vanishing point per step. Only a finite prefix of the other slices
must be frozen. This is a single transcript, including adaptivity. -/
theorem transcript (A : Data K) (n : ℕ) (D : Port K) (M : Code r k)
    (t : ℕ) (x : OracleCfg r (Fin k)) :
    ∃ (b : Bool) (m : ℕ) (Q : Finset (Probe K (Fin n))), Q.card ≤ t ∧
      ∀ B, silent A B n m Q → execute (read D B) M t x = b := by
  induction t generalizing x with
  | zero => exact ⟨_,0,∅,by simp,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨c,d,R,cost,first⟩ := one A n (D x.query.oracleQuery)
    obtain ⟨b,m,Q,le,rest⟩ := ih (M.advance x c)
    refine ⟨b,max d m,R ∪ Q,(Finset.card_union_le _ _).trans (by omega),fun B ok => ?_⟩
    have head := first B ⟨fun j a => ok.1 j (a.trans (le_max_left _ _)),
      fun v hv => ok.2 v (Finset.mem_union_left _ hv)⟩
    have tail := rest B ⟨fun j a => ok.1 j (a.trans (le_max_right _ _)),
      fun v hv => ok.2 v (Finset.mem_union_right _ hv)⟩
    rw [execute]
    exact (congrArg (fun z => execute (read D B) M t (M.advance x z)) head).trans tail

end
end BarrierRoundTrip.Joint

#print axioms BarrierRoundTrip.Joint.valid_run
#print axioms BarrierRoundTrip.Joint.transcript
