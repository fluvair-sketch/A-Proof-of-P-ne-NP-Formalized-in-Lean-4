import FeedbackRow

/-! Freeze every slot of one and the same batch except a chosen register. All such restrictions use the same pivot program and the same native witness printer. Each has its own forced reversal. No assumption is made that the two legal updates commute. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

def insertAt (A : W → W) (p : W) (L R : List W) (r : W) :=
  print A p (L++r::R)
def partition (p : W) (L R : List W) :=
  widthOK p L ∧ widthOK p R ∧ L.length+1+R.length ≤ Coast.Native.limit p.length

variable {L U : List W}
theorem any_register (g : eligible p) (a : chooses A) (t : Crossing.contest R)
    (v : partition p L U) :
    Legal p (L++U) (insertAt A p L U) (defend R p) := by
  have b : reserve p (L++U) := by
    refine ⟨fun x h => (List.mem_append.mp h).elim (v.1 x) (v.2.1 x),?_⟩
    rw [List.length_append];have := v.2.2;omega
  refine ⟨fun y h => ?_,(reacts g a t b).audit⟩
  have k : widthOK p (L++y::U) := by
    intro x f
    rcases List.mem_append.mp f with l|r
    · exact v.1 x l
    rcases List.mem_cons.mp r with rfl|r
    · exact h
    exact v.2.1 _ r
  have l : (L++y::U).length ≤ Coast.Native.limit p.length := by
    rw [List.length_append,List.length_cons]; have := v.2.2;omega
  have z := simultaneous g a k l
  refine ⟨z.1,fun x h => z.2 x ?_⟩
  simp only [List.mem_append,List.mem_cons] at h ⊢
  tauto

theorem away (g : eligible p) (a : chooses A) (t : Crossing.contest R)
    (v : widthOK p S) (l : S.length≤Coast.Native.limit p.length) :
    let c := print A p S
    let r := defend R p c
    agrees p c S ∧ r.length=Shore.width p ∧ ¬demand p c r ∧ r∉S := by
  have u := simultaneous g a v l
  have b := (t p g.1 (print A p S)).mp
    (fun k => g.2.1 ((Shore.original _).mpr ⟨g.1,_,u.1,k⟩))
  exact ⟨u,b.1,b.2,fun h => b.2 (u.2 _ h)⟩

theorem every_slot (g : eligible p) (a : chooses A) (t : Crossing.contest R)
    (v : partition p L U) (l : y.length=Shore.width p) :
    ∃ z : W, z.length=Shore.width p ∧
      insertAt A p L U y ≠ insertAt A p L U z ∧
      defend R p (insertAt A p L U y) ≠ defend R p (insertAt A p L U z) := by
  let f := insertAt A p L U
  let d := defend R p
  have w := any_register g a t v
  have u := new_row w l
  have h := new_row w u.1
  have e : d (f y)≠d (f (d (f y))) :=
    fun k => h.2 (List.mem_cons.mpr (.inl k.symm))
  exact ⟨d (f y),u.1,fun k => e (congrArg d k),e⟩

theorem frame (g : eligible p) (a : chooses A) (t : Crossing.contest R)
    (v : partition p L U) :
    let code := insertAt A p L U
    let row := defend R p
    let f := response p code row
    (∃ q, state p (L++U) q) ∧
    (¬∃ q, state p (L++U) q ∧ horizontal row q=q ∧ vertical code q=q) ∧
    (∀ q, state p (L++U) q → vertical code (horizontal row q)≠horizontal row (vertical code q)) ∧
    negative f ∧ (∀ y, ¬compatible f y) ∧
    ∀ rank : Fin (Shore.width p) → ℕ, ∃ u v, flags p code row u v ∧ rank v.1≤rank u.1 := by
  have q := any_register g a t v
  exact ⟨nonempty q,disjoint q,fun _ s => (not_commute q s).2.2.2.2,
    negative_of_no_fixed (no_fixed q),(odd_return q).2,noncausal q⟩

end Native

end
end KnotRoundTrip.Next.Feedback
