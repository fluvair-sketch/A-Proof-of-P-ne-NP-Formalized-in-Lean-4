import ExitChain

/-! Transport the finite-state property through the stock dense
description. Missing and sentinel states are outside the permitted
set, even in a counterfactual checkpoint query. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

def index (M : TM 1) (q : M.Q) : M.descOfTM.toTM.Q :=
  ⟨(M.stateEquiv q).val,Nat.lt_succ_of_lt
    (lt_of_lt_of_le (M.stateEquiv q).isLt (Nat.le_of_lt Nat.lt_two_pow_self))⟩
theorem injective (M : TM 1) : Function.Injective (index M) := by
  intro q r eq
  have e := congrArg (fun s : M.descOfTM.toTM.Q => s.val) eq
  exact M.stateEquiv.injective (Fin.ext e)

theorem halt (M : TM 1) : index M M.qhalt=M.descOfTM.toTM.qhalt := by
  apply Fin.ext
  exact (Nat.min_eq_left (Nat.le_trans (M.stateEquiv M.qhalt).isLt.le
    (Nat.le_of_lt Nat.lt_two_pow_self))).symm
theorem initial (M : TM 1) : index M M.qstart=M.descOfTM.toTM.qstart := by
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (M.stateEquiv M.qstart).isLt
    (Nat.le_of_lt Nat.lt_two_pow_self))).symm

theorem transition (M : TM 1) (q : M.Q) (i w o : Γ) :
    let d := M.δ q i (fun _ => w) o
    let k := M.descOfTM.toTM.δ (index M q) i (fun _ => w) o
    k.1=index M d.1 ∧ k.2.2.1=d.2.2.1 := by
  have act := M.descOfTM_lookup (M.stateEquiv q) i w o
  rw [descAct,Equiv.symm_apply_apply] at act
  dsimp only
  constructor
  · apply Fin.ext
    change min (M.descOfTM.lookup (M.stateEquiv q).val i w o).q' _=_
    rw [act]
    exact Nat.min_eq_left ((M.stateEquiv _).isLt.le.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  change (M.descOfTM.lookup (M.stateEquiv q).val i w o).wo=_
  rw [act]

def lifted (F : Rule M) : Monitor M.descOfTM.toTM.Q where
  valid s := ∃ q, index M q=s ∧ F.valid q
  armed s := ∃ q, index M q=s ∧ F.armed q
  hot := index M F.hot
theorem read_armed (F : Rule M) (q : M.Q) : (lifted F).armed (index M q) ↔ F.armed q := by
  constructor
  · rintro ⟨p,e,a⟩
    rw [←injective M e];exact a
  exact fun h => ⟨_,rfl,h⟩
def transport (F : Rule M) : Rule M.descOfTM.toTM where
  toMonitor := lifted F
  start := by
    rw [←initial,←halt,read_armed]
    exact ⟨⟨_,rfl,F.start.1⟩,F.start.2.1,fun g => F.start.2.2 (injective _ g)⟩
  move := by
    rintro _ ⟨q,rfl,u⟩ i w o
    dsimp only
    obtain ⟨a,b⟩ := transition M q i w o
    rw [a,b,←halt]
    have r := F.move q u i w o
    refine ⟨fun e => ?_,fun e => ?_⟩
    · obtain ⟨v,g⟩ := r.1 (mt (congrArg (index M)) e)
      exact ⟨⟨_,rfl,v⟩,fun h => g ((read_armed _ _).mp h)⟩
    obtain ⟨v,g⟩ := r.2 (injective _ e)
    exact ⟨⟨_,rfl,v⟩,fun t => congrArg (index M) (g t)⟩

def rule (D : TM k) : Rule (fixedNativeDesc D).toTM := transport (built D)
theorem starts (D : TM k) (junk : List Bool) :
    let q := (rawCompilerCheckpoint D junk).state
    (rule D).valid q ∧ ¬(rule D).armed q := by
  obtain ⟨a,b⟩ := beginning D (fixedNativeDesc D) junk
  exact ⟨⟨_,rfl,a⟩,fun t => b ((read_armed (built D) _).mp t)⟩

end
end KnotRoundTrip.Next.Shore.Verdict
