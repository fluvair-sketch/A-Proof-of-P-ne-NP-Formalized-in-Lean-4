import OracleClosed
import OracleDiagonalStream

/-! Local experiments may choose their finite queries adaptively.
Their maximum query length need only exist pointwise at each
stage and oracle. Such experiments cannot even converge pointwise
to a correct Boolean classification on the entire slice. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Filter Topology

def localRead (D : Set BooleanOracle) (f : BooleanOracle → Bool) :=
  ∀ A∈D, ∃ m, ∀ B∈D, sameTo m A B → f A=f B

def learns (D : Set BooleanOracle) (P : BooleanOracle → Prop)
    (F : ℕ → BooleanOracle → Bool) :=
  ∀ A∈D, ∃ k, ∀ n, k≤n → (F n A=true ↔ P A)

theorem local_cont {D : Set BooleanOracle} {f : BooleanOracle → Bool} (p : localRead D f) :
    ContinuousOn f D := by
  intro A a
  obtain ⟨m,h⟩ := p A a
  have r := (cylinder A m).filter_mono (nhdsWithin_le_nhds (s:=D))
  exact tendsto_const_nhds.congr' ((r.and eventually_mem_nhdsWithin).mono
    (fun B v => h B v.2 v.1))

theorem finite_obstruction {D : Set BooleanOracle} {P : BooleanOracle → Prop}
    (e : ∃ q : Stream → BooleanOracle, Continuous q ∧
      (∀ a, q a∈D) ∧ ∀ a, P (q a) ↔ finiteOn a)
    (F : ℕ → BooleanOracle → Bool) (c : ∀ n, ContinuousOn (F n) D) :
    ¬learns D P F := by
  obtain ⟨q,k,t,v⟩ := e
  intro l
  apply no_limit (fun n => F n ∘ q) (fun n => (c n).comp_continuous k t)
  intro a
  obtain ⟨m,h⟩ := l _ (t a)
  exact ⟨m,fun i r => (h i r).trans (v a)⟩

theorem local_failure {U T : BooleanOracle} (m : ℕ) (p : exposes U T)
    (F : ℕ → BooleanOracle → Bool) (c : ∀ n, localRead (extendsAt U T m) (F n)) :
    ¬learns (extendsAt U T m) Classes F ∧
    ¬learns (extendsAt U T m) (fun A => probe A∈det A) F := by
  let s := seed m p
  have ct := fun n => local_cont (c n)
  have mem (a) : limit s a∈extendsAt U T m := limit_in m p a
  exact ⟨finite_obstruction ⟨_,limit_cont s,mem,fun a => (classification s a).1⟩ F ct,
    finite_obstruction ⟨_,limit_cont s,mem,fun a => (classification s a).2.1⟩ F ct⟩

theorem no_converse (U : BooleanOracle) (s : Stage U) {P : BooleanOracle → Prop}
    (h : ∀ a, P (limit s a) ↔ finiteOn a) (D : Set BooleanOracle)
    (p : ∀ a, limit s a∈D) : ¬unionClosed {A | A∈D ∧ ¬P A} := by
  rintro ⟨C,c,e⟩
  apply never_closed_union
  refine ⟨fun i => limit s ⁻¹' C i,fun i => (c i).preimage (limit_cont s),fun a => ?_⟩
  have u := e (limit s a)
  simpa only [Set.mem_ofPred_eq,Set.mem_preimage,p a,true_and,h a,infiniteOn] using u

theorem negative_side {U T : BooleanOracle} (m : ℕ) (p : exposes U T) :
    ¬unionClosed {A | A∈extendsAt U T m ∧ ¬Classes A} ∧
    ¬unionClosed {A | A∈extendsAt U T m ∧ probe A∉det A} := by
  exact ⟨no_converse U (seed m p) (P:=Classes) (fun a => (classification _ _).1) _ (limit_in m p),
    no_converse U (seed m p) (P:=fun A => probe A∈det A) (fun a => (classification _ _).2.1) _ (limit_in m p)⟩

end
end KnotRoundTrip.Next.OracleControl
