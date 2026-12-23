import OwnControl

/-! The actual finalizer, including unreachable choices of the three
symbols at each active control state.  The last component of the
state is live only during rewind and commit. -/
namespace CoastlineQ.Own.Control
open Complexity Complexity.TM
open Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

variable (k : ℕ)

inductive Canonical : (writePackedVerdictTM k).Q → Prop
  | beginRead : Canonical (0,0,.blank,false)
  | count (r : Fin (3*k+3)) : Canonical (1,r,.blank,false)
  | save (a : Γ) : Canonical (2,0,a,false)
  | rewind (b : Bool) : Canonical (3,0,.blank,b)
  | commit (b : Bool) : Canonical (4,0,.blank,b)
  | done : Canonical (5,0,.blank,false)

def verdict : Zones (writePackedVerdictTM k) where
  valid := Canonical k
  marked q := q.1=4
  hot q := (q.1=3 ∨ q.1=4) ∧ q.2.2.2=true
  yes := (4,0,.blank,true)
  readHi := (1,0,.blank,false)
  readLo := (2,0,.one,false)

theorem first : Entry (verdict k) (writePackedVerdictTM k).qstart := by
  refine ⟨.beginRead,?_,?_,?_,?_⟩ <;> simp [verdict,writePackedVerdictTM]

private theorem pair_one (a w : Γ) :
    decSymΓ a w=Γ.one ↔ (a=Γ.one ∧ w=Γ.zero) := by
  cases a <;> cases w <;> decide

private theorem keeps (w : Γ) : (readBackWrite w).toΓ=w ∨ w=Γ.start := by
  by_cases h : w=Γ.start
  · exact Or.inr h
  exact Or.inl (toΓ_readBackWrite_of_ne_start h)

theorem verdict_law : Law (writePackedVerdictTM k) (verdict k) where
  liveHi := by simp [verdict,writePackedVerdictTM]
  liveLo := by simp [verdict,writePackedVerdictTM]
  distinct := fun e => (by decide : (1 : Fin 6) ≠ 2) (congrArg Prod.fst e)
  positive := by simp [verdict]
  quietHi := by simp [verdict]
  quietLo := by simp [verdict]
  step := by
    intro q i w o v live
    change Canonical k q at v
    cases v with
    | beginRead =>
      simp [verdict,writePackedVerdictTM,Canonical.count]
    | count r =>
      by_cases hr : r.val=0
      · have hz : r=0 := Fin.ext hr
        subst r
        simp [verdict,writePackedVerdictTM,Canonical.save]
        exact keeps w
      have hz : r≠0 := fun e => hr (congrArg Fin.val e)
      simp [verdict,writePackedVerdictTM,Canonical.count,hr,hz]
    | save a =>
      simp [verdict,writePackedVerdictTM,Canonical.rewind,pair_one]
    | rewind b =>
      by_cases h : o=Γ.start
      · simp [verdict,writePackedVerdictTM,h,Canonical.commit,moveLeftDir]
      simp [verdict,writePackedVerdictTM,h,Canonical.rewind]
    | commit b =>
      cases b <;> simp [verdict,writePackedVerdictTM,Canonical.done,Γw.ofBool,Γw.toΓ]
    | done => exact False.elim (live rfl)

end
end CoastlineQ.Own.Control
#print axioms CoastlineQ.Own.Control.verdict_law
