import CrossingHistory

/-! One new free digit halves the surviving equal-length block on the very machine whose own words we compare. Reads of old cells do not split it. A split does not imply an opposite Q answer. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
def stage (M : TM j) (u : Bits) (s : Bits) (t : ℕ) :=
  arrival M (Cylinder.code M (u++s)) ((header M++u).length+1) t
theorem all_stages (d : M.DecidesInTime Shore.Q T) (p : Bits) :
    ∃ t, ∀ s : Bits, stage M p s t := by
  have b : header M <+: header M++p := List.prefix_append _ _
  obtain ⟨t,h,_⟩ := reaches d (Nat.succ_pos _) b le_rfl
  refine ⟨t,fun s => ?_⟩
  obtain ⟨m,y⟩ := inside M p s
  exact (same_arrival h (common (u:=[]) (List.append_nil _).symm y.symm rfl)).2

theorem history_eq (l : extent M x t=extent M x u) : history M x t=history M x u := by
  ext y
  simp only [history,Finset.mem_filter,spatial,l]

theorem split (d : M.DecidesInTime Shore.Q T) {b : Bool} {s : Bits}
    (a : stage M p (b::s) t) :
    let z := Cylinder.code M (p++(b::s))
    history M z t=completions M p (s.length+1) ∧
    jointSet M z t=completions M (p++[b]) s.length ∧
    (history M z t).card=2^(s.length+1) ∧
    (jointSet M z t).card=2^s.length := by
  dsimp only
  have old := census _ _ a
  obtain ⟨i,r⟩ := all_stages d (p++[b])
  have u := census (p++[b]) _ (r s)
  have f := (old_cross M _ (r s)).1
  have e := (old_cross M _ a).2
  simp only [List.append_assoc,List.singleton_append] at f u
  have m : extent M (Cylinder.code M (p++b::s)) (t+1) =
      extent M (Cylinder.code M (p++b::s)) i := by
    rw [e,f];simp only [List.length_append,List.length_singleton];omega
  have k := ((same_window M _ t).trans (history_eq m)).trans u
  exact ⟨old,k,(congrArg Finset.card old).trans (many ..),(congrArg Finset.card k).trans (many ..)⟩

theorem no_change (v : pos M x t<extent M x t) : jointSet M x t=history M x t := by
  ext y
  simp only [jointSet,history,Finset.mem_filter,old_cell _ _ _ v]

theorem uniform_block (d : M.DecidesInTime Shore.Q T) :
    ∃ B, ∀ s : Bits, samePast M (header M) (Cylinder.code M s) B ∧
      arrival M (Cylinder.code M s) ((header M).length+1) B ∧
      history M (Cylinder.code M s) B=Cylinder.block M (Cylinder.code M s).length ∧
      (history M (Cylinder.code M s) B).card=2^s.length := by
  obtain ⟨B,a⟩ := common_time d
  refine ⟨B,fun s => ?_⟩
  obtain ⟨past,atB⟩ := a (Cylinder.code M s) ⟨s++[true],rfl⟩
  have e : history M (Cylinder.code M s) B=completions M [] s.length := by
    apply census [] s
    rw [List.append_nil,List.nil_append]
    exact atB
  refine ⟨past,atB,?_,(congrArg Finset.card e).trans (many ..)⟩
  rw [e,Cylinder.block,Cylinder.size,Nat.add_sub_cancel_left]
  rfl

end
end KnotRoundTrip.Next.Crossing
