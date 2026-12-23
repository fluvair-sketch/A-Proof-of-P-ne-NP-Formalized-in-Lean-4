import OracleSwitches
import Mathlib.Topology.Instances.Discrete

/-! The parameter space is Cantor space. Each query is locally
constant. The construction is continuous, with an explicit
prefix modulus. No effective enumeration of closed sets is claimed. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Filter Topology

theorem near (a : Stream) (k : ℕ) : ∀ᶠ b in 𝓝 a, agree k a b := by
  induction k with
  | zero => exact Eventually.of_forall fun _ _ t => (Nat.not_lt_zero _ t).elim
  | succ k ih =>
    have m : ∀ᶠ b in 𝓝 a, b k=a k := (continuous_apply k).continuousAt.eventually
      ((isOpen_discrete ({a k} : Set Bool)).eventually_mem (Set.mem_singleton _))
    refine (ih.and m).mono fun b h i r => ?_
    by_cases p : i=k
    · subst i;exact h.2.symm
    exact h.1 i (by omega)

def causal (F : Stream → BooleanOracle) :=
  ∀ k a b, agree k a b → sameTo k (F a) (F b)

theorem is_continuous {F : Stream → BooleanOracle} (p : causal F) : Continuous F := by
  refine continuous_pi fun z => continuous_iff_continuousAt.mpr fun a => ?_
  exact tendsto_const_nhds.congr' ((near a z.length).mono fun b h =>
    p _ a b h z le_rfl)

theorem limit_cont {U : BooleanOracle} (s : Stage U) : Continuous (limit s) :=
  is_continuous (fun _ _ _ => control s)

abbrev Classes (A : BooleanOracle) := det A=nondet A

def extendsAt (U T : BooleanOracle) (m : ℕ) :=
  {A : BooleanOracle | exposes U A ∧ sameTo m T A}

theorem limit_in {U T : BooleanOracle} (m : ℕ) (h : exposes U T) (a : Stream) :
    limit (seed m h) a∈extendsAt U T m := by
  have k : sameTo m (fill T m) (limit (seed m h) a) := locked (seed m h) a 0
  exact ⟨inherits _ _,(before T m).chain k le_rfl⟩

theorem either {U T : BooleanOracle} (m : ℕ) (h : exposes U T) :
    (∃ A∈extendsAt U T m, Classes A) ∧
    (∃ A∈extendsAt U T m, ¬Classes A ∧ probe A∈nondet A ∧ probe A∉det A) := by
  let s := seed m h
  have n : ¬finiteOn (fun _ => true) := fun ⟨k,u⟩ => Bool.false_ne_true (u k le_rfl).symm
  have r := classification s (fun _ => true)
  exact ⟨⟨_,⟨keeps h m,before T m⟩,filled T m⟩,
    ⟨_,limit_in m h _,mt r.1.mp n,r.2.2,mt r.2.1.mp n⟩⟩

/-- A population of closed sets can encode noncomputable information.
Only finite dependence of each output coordinate on the argument
is used below. -/
def unionClosed {X : Type} [TopologicalSpace X] (S : Set X) :=
  ∃ C : ℕ → Set X, (∀ i, IsClosed (C i)) ∧ ∀ x, x∈S ↔ ∃ i, x∈C i

def admits (S : Set Stream) (a : Stream) (n : ℕ) := ∃ b∈S, agree n a b

def stageIndex (C : ℕ → Set Stream) (a : Stream) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := stageIndex C a n
    if admits (C j) a (n+1) then j else j+1

def pulses (C : ℕ → Set Stream) (a : Stream) : Stream := fun n =>
  decide (stageIndex C a (n+1)≠stageIndex C a n)

variable (C : ℕ → Set Stream) {a b : Stream} {n : ℕ}

theorem index_dep (h : agree n a b) : stageIndex C a n=stageIndex C b n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have p (S) : admits S a (k+1) ↔ admits S b (k+1) := by
      refine exists_congr fun z => and_congr_right fun _ => ⟨fun m i v => ?_,fun m i v => ?_⟩
      · exact (h i v).symm.trans (m i v)
      exact (h i v).trans (m i v)
    rw [stageIndex,stageIndex,ih (fun i t => h i (by omega))]
    simp only [p]

theorem pulse_dep (h : agree n a b) : agree n (pulses C a) (pulses C b) := by
  intro k l
  have d (j : ℕ) (q : j≤n) : stageIndex C a j=stageIndex C b j :=
    index_dep C (fun i u => h i (u.trans_le q))
  rw [pulses,pulses,d k l.le,d _ l]

end
end KnotRoundTrip.Next.OracleControl
