import VLFibreStride
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card

/-! With n=m+1 even and at least 42, the control recognizes exactly
one of the 3^m placements for every ordering of the n clauses. -/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
variable {m : ℕ}

theorem canonical (p : Order m) : word p 0 ∈ Range.D := by
  apply Range.accepts
  refine First.leader (w:=seed m) (realizes p 0).1 ?_
  intro c hc
  obtain ⟨i,rfl⟩ := (blocks _ _ _).mp hc
  have e : place (0 : Digits m) i = 0 := by
    cases i using Fin.cases <;> simp [place]
  rw [block,e]
  exact ⟨key i.val,[pad i.val,pad i.val],rfl,seed_bit i⟩

theorem bad_leader {p : Order m} {d : Digits m} (ne : d ≠ 0) :
    Assignment.get (First.assignment (word p d)) 0 = true := by
  have hole : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨i,hi⟩ := hole
  apply (First.query (form p d) 0 (Nat.zero_le _)).mpr
  have here : block d i.succ ∈ form p d := (blocks _ _ _).mpr ⟨_,rfl⟩
  rw [block,place,Fin.cases_succ] at here
  have e : pad i.succ.val = (⟨true,0⟩ : Lit) := by simp [pad]
  generalize h : d i = j at here
  have diff : j ≠ 0 := h ▸ hi
  fin_cases j
  · contradiction
  · change [pad i.succ.val,key i.succ.val,pad i.succ.val] ∈ form p d at here
    rw [e] at here
    exact ⟨_,here⟩
  · change [pad i.succ.val,pad i.succ.val,key i.succ.val] ∈ form p d at here
    rw [e] at here
    exact ⟨_,here⟩

theorem exact_reader (big : 41 ≤ m) (odd : m%2=1) (p : Order m) (d : Digits m) :
    word p d ∈ Range.D ↔ d = 0 := by
  refine ⟨fun hit => ?_,fun e => by rw [e];exact canonical p⟩
  by_contra ne
  have wanted := (((source p d).2 _).mp hit).2
  have z : Assignment.get (Range.pick (word p d)) 0 = false := wanted 0
  rw [Range.pick,ite_eq_right (never_guessed big odd p d),bad_leader ne] at z
  contradiction

theorem image_target (big : 41 ≤ m) (odd : m%2=1) :
    targetSet m = Set.range (fun p : Order m => word p 0) := by
  ext x
  rw [targets]
  constructor
  · rintro ⟨mem,h⟩
    obtain ⟨p,d,rfl⟩ := complete x mem
    exact ⟨p,by rw [(exact_reader big odd p d).mp h]⟩
  · rintro ⟨p,rfl⟩
    exact ⟨source p 0,canonical p⟩

def whole (m : ℕ) (a : Order m × Digits m) := word a.1 a.2
def ordered (m : ℕ) (p : Order m) := word p 0

theorem inject_whole (m : ℕ) : Function.Injective (whole m) := by
  rintro ⟨p,d⟩ ⟨q,b⟩ h
  obtain ⟨same,dig⟩ := distinguish (show word p d=word q b from h)
  exact Prod.ext same dig

theorem inject_ordered (m : ℕ) : Function.Injective (ordered m) :=
  fun _ _ eq => (distinguish eq).1

theorem multiplicities (big : 41 ≤ m) (odd : m%2=1) :
    (sourceSet m).ncard = (m+1).factorial * 3^m ∧
    (targetSet m).ncard = (m+1).factorial := by
  have a : sourceSet m = Set.range (whole m) := representation
  have b : targetSet m = Set.range (ordered m) := image_target big odd
  rw [a,b,Set.ncard_range_of_injective (inject_whole m),
    Set.ncard_range_of_injective (inject_ordered m)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Order,Digits,Fintype.card_perm,
    Fintype.card_fin,Fintype.card_fun]
  simp

theorem copy_class {x y : Word} (h : x ∈ sourceSet m) :
    Range.Copy x y ↔ y ∈ targetSet m := by
  constructor
  · intro p
    exact ⟨p.1.trans h.1,fun w => (p.2 w).trans (h.2 w)⟩
  · intro p
    exact ⟨p.1.trans h.1.symm,fun w => (p.2 w).trans (h.2 w).symm⟩

end
end VerifierLift.Fibre
