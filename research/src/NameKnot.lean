import NameShared

/-! Exchange of two auxiliary variables, fixing every variable of
the actual elevator expansion and preserving the length of the entire
printed text. The address-dependent braid does detect the change. -/
namespace KnotRoundTrip.Next.NameSwap
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open JointLink (x0 y0)
open JointLink.Artin (lock)
open scoped Classical
noncomputable section

def swap (i : ℕ) := if i=0 then 1 else if i=1 then 0 else i

theorem twice : Function.Involutive swap := by
  intro i
  by_cases h : i=0
  · subst i;rfl
  by_cases q : i=1
  · subst i;rfl
  simp [swap,h,q]

theorem untouched (m : ℕ) (h : 2≤m) (φ : CNF) :
    (φ.mapVar (·+m)).mapVar swap = φ.mapVar (·+m) := by
  have a : Lit.mapVar swap ∘ Lit.mapVar (·+m) = Lit.mapVar (·+m) := by
    funext l
    have e : swap (l.var+m)=l.var+m := by unfold swap;split_ifs <;> omega
    simp only [Function.comp_apply,Lit.mapVar,e]
  have e : Clause.mapVar swap ∘ Clause.mapVar (·+m)=Clause.mapVar (·+m) := by
    funext c;rw [Function.comp_apply,Clause.mapVar,Clause.mapVar,List.map_map,a]
  rw [CNF.mapVar,CNF.mapVar,List.map_map,e]

theorem renamed (s : Bool) (z x : W) :
    (body s z x).mapVar swap=body (!s) z x := by
  rw [body,body,CNF.mapVar_append,CNF.mapVar_append,untouched 2 le_rfl,
    untouched (off x) (by unfold off;omega)]
  cases s <;> rfl

def marked (s : Bool) (x : W) (j : ℕ) :=
  Reverse.backward x0 (lock x0 y0 j) (here x) (label s x)≠1
def reading (s : Bool) (x : W) (j : ℕ) :=
  (JointLink.chart (Reverse.lastSet (here x) (label s x)).card j).eval (-4)

theorem exact_read (s : Bool) (x : W) (j : ℕ) :
    (marked s x j ↔ s=true ∧ x∈SAT.language) ∧
    reading s x j=(if s=true ∧ x∈SAT.language then (16:ℤ)^(2^j) else 0) := by
  obtain ⟨g,_,b⟩ := Thread.build
  have q : Plain.sound (label s x) (g (label s x)) (here x (label s x)) :=
    Center.honest b relation _ _ (arm s x)
  constructor
  · rw [marked,(Reverse.detect (b _) q j).1]
    simp only [returns]
    exact ⟨fun ⟨_,e,v,_⟩ => ⟨e,v⟩,fun ⟨e,v⟩ => ⟨_,e,v,rfl⟩⟩
  rw [reading,JointLink.minus,support]
  split <;> simp

/-- No invariant of the unmarked formula, even one that only respects
this single transposition, can determine this address-ordered signal. -/
theorem no_descent {A : Type} (I : CNF → A) (nat : ∀ φ, I (φ.mapVar swap)=I φ)
    (j : ℕ) :
    ¬∃ f : A → Prop, ∀ s x, f (I (body s (panel x) x)) ↔ marked s x j := by
  rintro ⟨f,h⟩
  have yes : ([]:W)∈SAT.language := ⟨[],rfl,[],rfl⟩
  have a := (h true []).mpr ((exact_read true [] j).1.mpr ⟨rfl,yes⟩)
  have e := nat (body false (panel []) [])
  rw [renamed,Bool.not_false] at e
  rw [e] at a
  exact Bool.false_ne_true ((exact_read false [] j).1.mp ((h false []).mp a)).1

theorem both_signals (e : P=NP) :
    Thread.Public issue ∧
    ∀ x∈SAT.language, ∀ j,
      (∀ s, ThreeSAT.Witness (label s x) []) ∧
      ¬marked false x j ∧ marked true x j ∧
      reading false x j=0 ∧ reading true x j=(16:ℤ)^(2^j) := by
  refine ⟨Center.uniform (P_subset_NP graph) e,fun x h j =>
    ⟨fun s => empty _ _,?_,(exact_read true x j).1.mpr ⟨rfl,h⟩,?_,?_⟩⟩
  · rw [(exact_read _ _ _).1];simp
  · rw [(exact_read _ _ _).2];simp
  rw [(exact_read _ _ _).2,ite_eq_left ⟨rfl,h⟩]

end
end KnotRoundTrip.Next.NameSwap
