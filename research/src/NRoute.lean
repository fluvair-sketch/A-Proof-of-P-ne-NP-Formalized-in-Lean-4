import NSpread
import Mathlib.Logic.Equiv.Fin.Basic

/-! One backward pointer per coordinate. A row's 2-CNF constraints
are (x_j = value_j) or (x_pointer(j) = false). A strict pointer
can only name an earlier 1 in the proposed maximum. -/
namespace KnotRoundTrip.Next.Fan
open Finset
open scoped Classical
noncomputable section

structure Rule (n : ℕ) where
  value : Block n
  atBit : Fin n → Fin n
  back : ∀ j, atBit j=j ∨ (atBit j<j ∧ value (atBit j)=true)

variable {n t : ℕ}

def Rule.fits (a : Rule n) (u : Block n) :=
  ∀ j, u j=a.value j ∨ u (a.atBit j)=false
theorem Rule.self (a : Rule n) : a.fits a.value := fun _ => Or.inl rfl
theorem Rule.dark (a : Rule n) : a.fits (fun _ => false) := fun _ => Or.inr rfl
theorem Rule.high {a : Rule n} {u : Block n} (m : a.fits u) (j : Fin n)
    (prior : ∀ i, i<j → u i=a.value i) (h : u j=true) : a.value j=true := by
  rcases m j with e|e
  · exact e.symm.trans h
  rcases a.back j with w|⟨l,w⟩
  · rw [w,h] at e;contradiction
  rw [prior _ l,w] at e;contradiction

def count (t : ℕ) := 4*t*width t
def flatten (v : Row t) : Block (count t) :=
  fun j => v (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
def pivot (p : Plan t) (i : Fin (4*t)) : Fin (width t) :=
  ⟨(p i).val,by have := (p i).isLt;unfold width;omega⟩
def address (i : Fin (4*t)) (a : Fin (width t)) : Fin (count t) :=
  finProdFinEquiv (i,a)

theorem get (v : Row t) (i : Fin (4*t)) (a : Fin (width t)) :
    flatten v (address i a)=v i a := by simp [flatten,address]

theorem injection : Function.Injective (@flatten t) := by
  intro u v e;funext i a
  exact (get u i a).symm.trans ((congrFun e _).trans (get v i a))

def prev (v : Row t) (p : Plan t) (j : Fin (count t)) :=
  let i := (finProdFinEquiv.symm j).1
  let a := (finProdFinEquiv.symm j).2
  if pivot p i < a ∧ v i (pivot p i)=true then address i (pivot p i) else j

theorem formula_prev (v : Row t) (p : Plan t) (i : Fin (4*t)) (a : Fin (width t)) :
    prev v p (address i a) =
    if pivot p i < a ∧ v i (pivot p i)=true then address i (pivot p i) else address i a := by
  simp [prev,address]

def make (v : Row t) (p : Plan t) : Rule (count t) where
  value := flatten v
  atBit := prev v p
  back := by
    intro j
    obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective j
    change prev v p (address i a) = address i a ∨ _
    simp only [show finProdFinEquiv (i,a)=address i a from rfl,formula_prev]
    split
    · rename_i h
      right
      refine ⟨?_,by rw [get];exact h.2⟩
      exact Nat.add_lt_add_right h.1 _
    · exact Or.inl rfl

theorem allowed {v x : Row t} {p : Plan t} (h : near v p x) :
    (make v p).fits (flatten x) := by
  obtain ⟨b,w,rfl,⟨a,i,g,r⟩,pre⟩ := h
  have eq : a=pivot p b := Fin.ext i
  subst a
  intro j
  obtain ⟨⟨c,u⟩,rfl⟩ := finProdFinEquiv.surjective j
  change flatten _ (address c u)=flatten v (address c u) ∨
    flatten _ (prev v p (address c u))=false
  rw [get,get]
  by_cases l : c=b
  · subst c
    rw [Function.update_self,formula_prev]
    rcases lt_trichotomy u (pivot p b) with sm|e|big
    · exact Or.inl (pre _ sm)
    · subst u
      right
      simpa [get] using r
    · right;rw [ite_eq_left ⟨big,g⟩,get,Function.update_self,r]
  exact Or.inl (by rw [Function.update_of_ne l])

theorem certify (pos : 0<t) {J : Type} [Fintype J] (S : J → Finset (Row t))
    (room : Fintype.card J * (4*t)<2^t) :
    ∃ (v : Row t) (p : Plan t), ∀ j, v∈S j →
       2^t ≤ ((S j).filter fun w => w≠v ∧ (make v p).fits (flatten w)).card := by
  obtain ⟨v,p,h⟩ := spread pos S room
  refine ⟨v,p,fun j m => (h j m).trans (card_le_card ?_)⟩
  intro w a
  obtain ⟨u,ok⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨u,fun e => not_self v p (e ▸ ok),allowed ok⟩

end
end KnotRoundTrip.Next.Fan
