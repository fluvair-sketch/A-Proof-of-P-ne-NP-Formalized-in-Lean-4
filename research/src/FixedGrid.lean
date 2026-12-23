import ForkCover

/-! # Keeping a single history per side is a stricter condition

The sets of compared raw cells determine the criterion. In particular, any
five raw lines cover all cells. The corresponding five parity equations do
not determine two ordinary complete histories agreeing on those five lines.
-/
namespace FixedGrid
open MagicGrid
open scoped Classical
noncomputable section

def rawMatch (D : Set Context) := ∃ X Y : Grid, tests false X ∧ tests true Y ∧
  ∀ c ∈ D, see X c = see Y c

def missed (D : Set Context) := ∃ i j : Idx, (false,i) ∉ D ∧ (true,j) ∉ D

private def flip (X : Grid) (i j : Idx) : Grid :=
  fun a b => X a b ^^ (decide (a=i) && decide (b=j))

private theorem one_xor (i : Idx) (t : Triple) :
    parity (fun k => t k ^^ decide (k=i)) = !parity t := by
  have f : ∀ j : Idx, ∀ a b c : Bool,
      (((a ^^ decide ((0 : Idx)=j)) ^^ (b ^^ decide ((1 : Idx)=j))) ^^ (c ^^ decide ((2 : Idx)=j))) =
        !((a ^^ b) ^^ c) := by decide
  exact f i (t 0) (t 1) (t 2)

/-- A history on each side agreeing outside exactly one chosen index. -/
theorem defect (i j : Idx) : ∃ X Y : Grid, tests false X ∧ tests true Y ∧
    ∀ a b, X a b ≠ Y a b ↔ a=i ∧ b=j := by
  let X := puncture (true,j)
  let Y := flip X i j
  refine ⟨X,Y,fun r => (one_fault _ _).mpr (by simp),?_,?_⟩
  · intro k
    by_cases e : k=j
    · subst k
      have bad : ¬ ok X (true,j) := fun pass => (one_fault _ _).mp pass rfl
      have eq : see Y (true,j) = fun u => see X (true,j) u ^^ decide (u=i) := by
        funext u; simp [Y,flip,see]
      rw [ok,eq,one_xor]
      exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ bad
    · have eq : see Y (true,k) = see X (true,k) := by
        funext u;simp [Y,flip,see,e]
      rw [ok,eq]
      exact (one_fault (true,j) (true,k)).mpr (by simp [e])
  · intro a b
    unfold Y flip
    by_cases r : a=i <;> by_cases c : b=j <;> simp [r,c]

theorem criterion (D : Set Context) : rawMatch D ↔ missed D := by
  constructor
  · rintro ⟨X,Y,l,r,h⟩
    have ne : X ≠ Y := fun e => incompatible (X:=X) l (e.symm ▸ r)
    obtain ⟨i,u⟩ := Function.ne_iff.mp ne
    obtain ⟨j,v⟩ := Function.ne_iff.mp u
    exact ⟨i,j,fun hr => v (congrFun (h (false,i) hr) j),
      fun hc => v (congrFun (h (true,j) hc) i)⟩
  · rintro ⟨i,j,ri,cj⟩
    obtain ⟨X,Y,l,r,s⟩ := defect i j
    refine ⟨X,Y,l,r,?_⟩
    rintro ⟨a,k⟩ mem
    funext t
    cases a
    · exact Classical.byContradiction fun bad => ri (((s k t).mp bad).1 ▸ mem)
    · exact Classical.byContradiction fun bad => cj (((s t k).mp bad).2 ▸ mem)

theorem no_five (c : Context) : ¬ rawMatch {d | d ≠ c} := by
  intro h
  obtain ⟨i,j,l,r⟩ := (criterion _).mp h
  have e : (false,i) = c := Classical.byContradiction l
  have f : (true,j) = c := Classical.byContradiction r
  exact Bool.false_ne_true (congrArg Prod.fst (e.trans f.symm))
end
end FixedGrid
