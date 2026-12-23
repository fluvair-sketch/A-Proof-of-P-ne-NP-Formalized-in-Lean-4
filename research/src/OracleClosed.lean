import OracleRun
import OraclePattern
import KnotTime

/-! Upper bound for one fixed oracle witness problem. In the
product topology, membership of that problem in deterministic
polynomial time is a countable union of closed conditions.
This upper bound is not asserted here for the whole class equality. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Filter Topology
open OracleCompile (Job)

theorem cylinder (A : BooleanOracle) (m : ℕ) : ∀ᶠ B in 𝓝 A, sameTo m A B := by
  have finite : {z : W | z.length≤m}.Finite := by
    refine (KnotRoundTrip.Time.inputs m).finite_toSet.subset ?_
    intro z h
    exact (Complexity.mem_keySet).mpr ⟨h,True.intro⟩
  exact (eventually_all_finite finite).mpr (fun z _ =>
    ((continuous_apply z : Continuous (fun A : BooleanOracle => A z)).continuousAt.eventually
      ((isOpen_discrete ({A z} : Set Bool)).eventually_mem (Set.mem_singleton _))).mono
        (fun _ h => Eq.symm h))

theorem determined {A B : BooleanOracle} {j : Job} {x : W}
    (h : sameTo (budget j x.length) A B) : checkAt j x A ↔ checkAt j x B := by
  have v : changes A x.length ↔ changes B x.length := by
    apply exists_congr
    intro y
    apply and_congr_right;intro t
    rw [h (true::y) (by rw [List.length_cons,t];exact le_max_left _ _)]
  have m := uses (A:=A) (B:=B) j.code (time j x.length) (OracleCfg.init j.code.start x)
  have r := m (fun w s => h w (by
    change w.length<0+time j x.length at s
    rw [zero_add] at s
    exact s.le.trans (le_max_right _ _)))
  rw [checkAt,checkAt,r,decide_eq_decide.mpr v]

def valid (j : Job) := {A : BooleanOracle | genuine j ∧ ∀ x, checkAt j x A}

theorem valid_closed (j : Job) : IsClosed (valid j) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro A bad
  by_cases g : genuine j
  · have f : ¬∀ x, checkAt j x A := fun p => bad ⟨g,p⟩
    push Not at f
    obtain ⟨x,p⟩ := f
    exact (cylinder A (budget j x.length)).mono (fun B h w =>
      p ((determined h).mpr (w.2 x)))
  exact Eventually.of_forall (fun B h => g h.1)

def doable := {A : BooleanOracle | probe A∈det A}
def by_number (n : ℕ) :=
  if t : ∃ j : Job, j.number=n then valid t.choose else ∅

theorem upper : unionClosed doable := by
  refine ⟨by_number,fun n => ?_,fun A => ?_⟩
  · rw [by_number];split
    · exact valid_closed _
    exact isClosed_empty
  change probe A∈det A ↔ _
  rw [checked]
  constructor
  · rintro ⟨j,v,o⟩
    have h : ∃ i : Job, i.number=j.number := ⟨j,rfl⟩
    refine ⟨j.number,?_⟩
    rw [by_number,dite_eq_left h,Job.number_injective h.choose_spec]
    exact ⟨v,o⟩
  rintro ⟨n,h⟩
  rw [by_number] at h
  split at h
  · rename_i e;exact ⟨e.choose,h⟩
  contradiction

theorem exact_level :
    unionClosed doable ∧
    ∀ S : Set Stream, unionClosed S → ∀ (U T : BooleanOracle), exposes U T →
      ∀ m : ℕ, ∃ F : Stream → BooleanOracle, Continuous F ∧ causal F ∧
        Set.range F ⊆ extendsAt U T m ∧ F ⁻¹' doable=S ∧
        ∀ x, Classes (F x) ↔ x∈S := by
  refine ⟨upper,fun S h U T p m => ?_⟩
  obtain ⟨F,c,d,e,g,q,_⟩ := universal h m p
  exact ⟨F,c,d,by rintro _ ⟨x,rfl⟩;exact e _,Set.ext q,g⟩

end
end KnotRoundTrip.Next.OracleControl
