import FourthPin

/-! Normalize the five actual occupied slot coordinates. The link is a projected space on one fixed layer of the new 3-CNF, not the whole unprojected cubical realization. Its boundary is common to both alternatives. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Apex (Point mass)
open scoped ContinuousMap
variable {s : Bool}
def surface (z : W) (s : Bool) : Set Point :=
  {p | Apex.positive p ∧ mass p=1 ∧ sees z s (decide (p.1≠0)) (decide (p.2.1≠0))
    (decide (p.2.2.1≠0)) (decide (p.2.2.2.1≠0)) (decide (p.2.2.2.2≠0))}
def fillable (z : W) (s : Bool) := ContractibleSpace ↥(surface z s)
theorem shape (x : W) (s : Bool) : surface (middle x) s = Apex.link (mark x) s := by
  ext p
  exact and_congr_right fun _ => and_congr_right fun _ => original x
theorem fill (x : W) (s : Bool) : fillable (middle x) s ↔ s=false ∨ x∈SAT.language := by
  rw [fillable,shape,Apex.classify]
  cases s <;> simp [mark]
theorem main (x : W) :
    fillable (middle x) false ∧
    (fillable (middle x) true ↔ question (middle x)∈ThreeSAT.language) ∧
    (slots (middle x) true=20 ↔ fillable (middle x) true) ∧
    (parity (middle x) true false false true=true ↔ ¬fillable (middle x) true) := by
  rw [fill,fill,(counts x).2,unique,←express,answer]
  by_cases p : x∈SAT.language <;> simp [mark,p]
theorem ring (t : x∉SAT.language) : Nonempty (↥(surface (middle x) true) ≃ₕ Apex.Ring) := by
  rw [shape,mark,decide_eq_true t]
  exact ⟨Apex.loop⟩

def detects (B : Language) := ∀ x, middle x∈B ↔ fillable (middle x) true
theorem obstruction :
    (∃ B∈P, detects B) ↔ P=NP := by
  constructor
  · rintro ⟨B,h,u⟩
    have r : SAT.language ≤ₚ B := by
      refine ⟨middle,first_fp,fun x => ?_⟩
      rw [u x,fill]
      simp
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P h)
  intro eq
  exact ⟨language,hard_slot.mem_P_iff_P_eq_NP.mpr eq,
    fun x => (express _).trans (main x).2.1.symm⟩

theorem same_trigger (x : W) :
    let z := middle x
    (Scope.Arity.word (input x)=z ∧ Elevator.Middle.asks z) ∧
    (∀ h, Thread.best (input x) h → (target h ↔ fillable z true)) ∧
    (BarrierRoundTrip.Positive.yes (input x) (gate z) ↔ fillable z true) ∧
    ((slots z false, slots z true)=(20,19) ↔ ¬fillable z true) ∧
    (parity z true false false true=true ↔ ¬fillable z true) := by
  dsimp only
  refine ⟨⟨rfl,asked x⟩,fun h k => ((shared x).2.2.2 h k).trans (main x).2.1.symm,
    (shared x).2.2.1.trans (main x).2.1.symm,?_,(main x).2.2.2⟩
  rw [(counts x).1,(counts x).2,fill]
  by_cases p : x∈SAT.language <;> simp [p]

end
end KnotRoundTrip.Next.Fourth
