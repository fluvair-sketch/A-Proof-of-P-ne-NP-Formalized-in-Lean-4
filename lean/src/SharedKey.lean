import Checker

/-! # The extra coordinate must separate the two orientations in each column

The statements concern only the indicated four inputs. Every actual input
already includes the formula. This diagnostic never inserts a new field into it.
-/
namespace SharedKey
open Checker Pooled
open scoped Classical
noncomputable section
variable {Y X : Type} {W : Cell → Y}

def good (W : Cell → Y) (d : Y → Bool) := ∀ i, d (W i) = true ↔ i.2 = i.1

def reads (W : Cell → Y) := ∃ d, good W d

def add (W : Cell → Y) (x : Cell → X) (i : Cell) := (W i,x i)

theorem necessary (h : Matched W) {x : Cell → X} (solves : reads (add W x)) :
    ∀ b, x (false,b) ≠ x (true,b) := by
  obtain ⟨d,hd⟩ := solves
  intro b eq
  have idem : add W x (false,b) = add W x (true,b) := Prod.ext (h.horizontal b) eq
  have a : b = false ↔ b = true := (hd (false,b)).symm.trans
    ((iff_of_eq (congrArg (fun y => d y = true) idem)).trans (hd (true,b)))
  cases b <;> simp at a

theorem criterion (h : Matched W) (x : Cell → X) :
    reads (add W x) ↔ ∀ b, x (false,b) ≠ x (true,b) := by
  refine ⟨necessary h,?_⟩
  intro extra
  have inj : Function.Injective (add W x) := by
    rintro ⟨r,b⟩ ⟨s,c⟩ eq
    obtain ⟨e,g⟩ := Prod.mk.inj eq
    have bc : b = c := (column h _ _).mp e
    subst c
    cases r <;> cases s
    · rfl
    · exact (extra b g).elim
    · exact (extra b g.symm).elim
    · rfl
  refine ⟨fun y => decide (∃ i, add W x i = y ∧ i.2 = i.1),?_⟩
  intro i
  simp only [decide_eq_true_eq]
  refine ⟨?_,fun u => ⟨i,rfl,u⟩⟩
  rintro ⟨j,e,hj⟩
  exact inj e ▸ hj

theorem no_old (h : Matched W) (g : Y → X) : ¬ reads (add W (g ∘ W)) := by
  intro sol
  exact necessary h sol false (congrArg g (h.horizontal false))

theorem row_bit (h : Matched W) : reads (add W Prod.fst) :=
  (criterion h _).mpr (fun _ => Bool.false_ne_true)

/-- Removing this one extra bit loses one unit of normalized signed energy.
This is the between-board term alone, not a within-board error. -/
theorem missing_unit (h : Matched W) :
    (∑ i, (fit (fun j => (j.1,W j)) sign i - fit W sign i)^2) / 4 = 1 := by
  have dec := split W sign Prod.fst
  rw [(energy h).2.2.1,(energy h).2.2.2,zero_add] at dec
  rw [← dec];norm_num

/-- A table that is correct on one side reverses every required answer
on the other side, even if the decoder is completely nonlinear. -/
theorem reversed (h : Matched W) (d : Y → Bool) (r : Bool)
    (correct : ∀ b, d (W (r,b)) = true ↔ b = r) :
    ∀ b, d (W (!r,b)) = true ↔ b ≠ !r := by
  intro b
  have e : W (!r,b) = W (r,b) := (column h _ _).mpr rfl
  rw [e,correct]
  cases r <;> cases b <;> decide
end
end SharedKey
