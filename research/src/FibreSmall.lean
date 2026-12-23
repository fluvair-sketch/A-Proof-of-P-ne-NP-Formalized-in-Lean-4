import FibreRich
import DuoResult

/-! One positive loop-bearing fibre and its one-literal control.
The positive literal is last in both clauses. The policy, inside
the single expansion, supplies every tag on both layers. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}


def source (b : Bool) : CNF :=
  [[Lit.negVar 0,⟨b,1⟩,Lit.pos 2],[Lit.negVar 2,Lit.negVar 1,Lit.pos 0]]
def exampleBoard (b : Bool) := message (source b)
theorem final_sign (b : Bool) : last (source b) := by
  intro c v
  simp [source] at v
  rcases v with rfl|rfl <;> exact ⟨_,_,_,rfl,rfl⟩
theorem tidy (b : Bool) : clean (source b)=source b := by
  have h : ∀ c∈source b, compatible c := by
    intro c k
    simp [source] at k
    rcases k with rfl|rfl <;>
      simp [compatible,Lit.pos,Lit.negVar]
  exact List.filter_eq_self.mpr (fun _ v => decide_eq_true (h _ v))
theorem input (b : Bool) : exampleBoard b = Overall.fixed (source b).encode := by
  rw [exampleBoard,message,tidy,Tandem.middle,Overall.hit]
theorem width (b : Bool) : (exampleBoard b).length=132 := by
  have e : (source b).encode.length=40 := by cases b <;> rfl
  rw [exampleBoard,message,tidy,Tandem.middle,Overall.word_size,Overall.exact_size,e]
theorem same (b : Bool) : cube (source b)=cube (Duo.form b) := by
  have q : Chambers.width (source b)=Chambers.width (Duo.form b) := by cases b <;> rfl
  have h (a : TotalAssignment) : CNF.evalTotal a (source b)=CNF.evalTotal a (Duo.form b) := by
    simp only [source,Duo.form,CNF.evalTotal,Clause.evalTotal,List.any_cons,List.any_nil,
      List.all_cons,List.all_nil]
    simp [Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
  simp only [cube,vertex,h,q]

theorem counterpart (b : Bool) :
    Nonempty (↥(region (exampleBoard b) peak) ≃ₕ ↥(cube (Duo.form b))) := by
  rw [←same b]
  exact every (last_three (final_sign b))
theorem distinct_fibres :
    (∀ b, represented (exampleBoard b)) ∧
    (∃! d, exceptional (exampleBoard true) d) ∧
    (¬∃ d, exceptional (exampleBoard false) d) ∧
    ∀ b, ContractibleSpace ↥(region (exampleBoard b) {peak with mode:=true}) := by
  have v (b) : represented (exampleBoard b) := represent (final_sign b)
  obtain ⟨f⟩ := counterpart true
  obtain ⟨g⟩ := counterpart false
  refine ⟨v,(classification (v _) f).mpr Duo.essential,?_,?_⟩
  · rintro ⟨d,k⟩
    obtain rfl := unique _ _ k
    exact k.2 (g.contractibleSpace_iff.mpr Duo.contracts)
  intro b
  apply regular (by intro e;have u := congrArg Slot.mode e;contradiction)
  apply (exists_iff _ _).mpr
  exact Single.all.mpr ⟨_,high_ticket (v b).1⟩

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
