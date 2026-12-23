import OutsideCut

/-! # Port 3: sound local sealing, with the initial witness retained

The proof tree uses genuine public words. A leaf checked too early does not
qualify. Signatures, not private gate values, are the Boolean unknowns.
The native convention tests a prefix itself before descending.
-/
namespace LocalExit
open LivePairs LiveFork FullExterior CheckedMenu
open Complexity.SAT.ThreeSAT (Witness witness_length_le)
open scoped Classical
noncomputable section

abbrev Name := List ℕ
inductive Sealed (k : ℕ) (D : Set Query) : Name → Prop where
 | leaf (q : Query) (row : q ∈ D) (cap : q.1.length+1 ≤ q.2.length)
    (failed : ¬ Witness q.1 q.2) : Sealed k D (view k q)
 | fork (q : Query) (row : q ∈ D) (room : q.2.length < q.1.length+1)
    (failed : ¬ Witness q.1 q.2) (left : Sealed k D (view k (child q false)))
    (right : Sealed k D (view k (child q true))) : Sealed k D (view k q)

variable {k : ℕ} {D : Set Query}

theorem cap_dead {q : Query} (cap : q.1.length+1 ≤ q.2.length)
    (no : ¬Witness q.1 q.2) : ¬yes q := by
  rintro ⟨w,e,rest,rfl'⟩
  have le := witness_length_le _ _ e
  have len := congrArg List.length rfl'
  rw [List.length_append] at len
  have empty : rest=[] := List.length_eq_zero_iff.mp (by omega)
  rw [empty,List.append_nil] at rfl';exact no (rfl'.symm ▸ e)

theorem all_dead (k : ℕ) (q : Query) (neg : ¬yes q) : Sealed k Set.univ (view k q) := by
  suffices ∀ n, ∀ z : Query, z.1.length+1 ≤ z.2.length+n → ¬yes z →
      Sealed k Set.univ (view k z) from this (q.1.length+1) q (by omega) neg
  intro n
  induction n with
  | zero =>
    intro z le no
    exact .leaf z trivial (by omega) (fun h => no ⟨_,h,List.prefix_rfl⟩)
  | succ n ih =>
    intro z le no
    have fail : ¬Witness z.1 z.2 := fun h => no ⟨_,h,List.prefix_rfl⟩
    by_cases e : z.1.length+1 ≤ z.2.length
    · exact .leaf z trivial e fail
    have both (b : Bool) : Sealed k Set.univ (view k (child z b)) := by
      apply ih
      · simp [child,LiveFork.append];omega
      · exact fun h => no (PrefixMotion.inherited (s:=[b]) h)
    exact .fork z trivial (by omega) fail (both false) (both true)

/-- Follow a seal until the live type hits a dead representative. -/
theorem extract {x : Query} (pos : yes x) (h : Sealed k D (view k x)) :
    ∃ a b, yes a ∧ b ∈ D ∧ ¬yes b ∧ view k a=view k b := by
  suffices ∀ s, Sealed k D s → ∀ q : Query, yes q → view k q=s →
      ∃ a b, yes a ∧ b ∈ D ∧ ¬yes b ∧ view k a=view k b from this _ h x pos rfl
  intro s proof
  induction proof with
  | leaf q row cap failed =>
    exact fun x live eq => ⟨x,q,live,row,cap_dead cap failed,eq⟩
  | fork q row room _ _ _ ih0 ih1 =>
    intro x live eq
    by_cases hq : yes q
    · rcases SolverImage.children hq room with l|r
      · exact ih0 (child q false) l rfl
      · exact ih1 (child q true) r rfl
    · exact ⟨x,q,live,row,hq,eq⟩

theorem criterion : (∀ k, ∃ x, yes x ∧ Sealed k Set.univ (view k x)) ↔
    ∃ u v, opposed u v := by
  rw [← DefectStream.opposite,LivePairs.levels]
  apply forall_congr';intro n;constructor
  · rintro ⟨x,p,h⟩
    obtain ⟨a,b,l,_,r,e⟩ := extract p h
    exact ⟨(a,b),⟨l,r⟩,e⟩
  · rintro ⟨⟨a,b⟩,⟨l,r⟩,e⟩
    change view n a=view n b at e
    exact ⟨a,l,e.symm ▸ all_dead n b r⟩

def respects (k : ℕ) (D : Set Query) (y : Name → Bool) :=
  ∀ q ∈ D, ¬Witness q.1 q.2 → y (view k q) =
    if q.1.length+1 ≤ q.2.length then true
    else (y (view k (child q false)) && y (view k (child q true)))

theorem forced {y : Name → Bool} (e : respects k D y) {s} (h : Sealed k D s) : y s=true := by
  induction h with
  | leaf q mem cap fail => rw [e q mem fail,ite_eq_left cap]
  | fork q mem room fail _ _ left right =>
    rw [e q mem fail,ite_eq_right (Nat.not_le.mpr room),left,right];rfl

theorem anchor_conflict {x : Query} (h : Sealed k D (view k x))
    {y : Name → Bool} (localRules : respects k D y) (root : y (view k x)=false) : False := by
  exact Bool.false_ne_true (root.symm.trans (forced localRules h))
end
end LocalExit
