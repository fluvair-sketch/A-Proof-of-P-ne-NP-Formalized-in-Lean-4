import OwnPortFillData

/-! Exact behavior of the uniform partial-assignment extension.
If a completion is possible, every negative requirement selected
by the procedure is satisfied by every actual completion. -/
namespace CoastlineQ.Own.Port.Fill
open Complexity Complexity.SAT
open Needle (Bits)
open scoped Classical
noncomputable section

variable {i j : ℕ} {z u w : Bits} {φ : CNF}

theorem pref (z u : Bits) : u <+: fill z u := List.prefix_append .. 

theorem size (z u : Bits) : (fill z u).length=max u.length (z.length+1) := by
  simp only [fill,List.length_append,List.length_map,List.length_range]
  omega

theorem keep (before : u <+: w) (lt : i<u.length) :
    Assignment.get w i=Assignment.get u i := by
  obtain ⟨r,rfl⟩ := before
  rw [Assignment.get,Assignment.get,List.getElem?_append_left lt]

theorem fresh (past : u.length≤j) (fits : j≤z.length) :
    Assignment.get (fill z u) j=decide (¬blocked z u j) := by
  have l : j-u.length<(List.range (z.length+1-u.length)).length := by
    rw [List.length_range];omega
  rw [Assignment.get,fill,List.getElem?_append_right past,List.getElem?_map,
    List.getElem?_eq_getElem l]
  simp [Nat.add_sub_of_le past]

theorem forced (alignment : ∀ i k, occurs φ.encode i k ↔ pin i k false∈φ)
    (model : CNF.eval w φ=true) (yes : u <+: w) (h : blocked φ.encode u j) :
    Assignment.get w j=false := by
  obtain ⟨k,small,zero,occ⟩ := h
  have clause := (List.all_eq_true.mp model) _ ((alignment k j).mp occ)
  have val : Assignment.get w k=false := (keep yes small).trans zero
  simpa [pin,Clause.eval,Lit.eval,val] using clause

theorem origin (clear : ¬blocked z u i) (l : i≤z.length)
    (no : Assignment.get (fill z u) i≠true) : i<u.length ∧ Assignment.get u i=false := by
  have short : i<u.length := by
    by_contra! late
    exact no ((fresh late l).trans (decide_eq_true clear))
  exact ⟨short,Bool.eq_false_iff.mpr (fun e => no ((keep (pref z u) short).trans e))⟩

theorem follow (alignment : ∀ i k, occurs φ.encode i k ↔ pin i k false∈φ)
    (model : CNF.eval w φ=true) (yes : u <+: w)
    (l : j≤φ.encode.length) (neg : Assignment.get w j=false → blocked φ.encode u j) :
    Assignment.get (fill φ.encode u) j=Assignment.get w j := by
  rcases lt_or_ge j u.length with old|new
  · exact (keep (pref _ _) old).trans (keep yes old).symm
  rw [fresh new l]
  by_cases off : blocked φ.encode u j
  · rw [forced alignment model yes off,decide_eq_false (not_not.mpr off)]
  rw [decide_eq_true off]
  exact (Bool.eq_true_of_not_eq_false (mt neg off)).symm

end
end CoastlineQ.Own.Port.Fill
#print axioms CoastlineQ.Own.Port.Fill.follow
#print axioms CoastlineQ.Own.Port.Fill.origin
