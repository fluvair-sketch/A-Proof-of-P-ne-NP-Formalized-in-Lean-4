import LatticeSize

/-! The shared subcube contains a single unitriangular minor of arbitrary allowed dimension. All its entries are identical across the retained packets. If the dimension is still within the interpolation limit, one new code passes every row everywhere on that subcube and forces a fresh failure on each input. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

variable {C : ℕ → RawCircuit} {R : Word → Word} {r' : ℕ → Word} {X : Face m}

def uniformRest (M : TM j) (X : Face m) (R : Word → Word) (C : ℕ → RawCircuit)
    (r : ℕ → Word) (k : ℕ) :=
  ∃ D : RawCircuit, cheap M m D ∧
    (∀ i<k, enforce M X (r i) D) ∧
    (∀ i<k, C i≠D) ∧
    ∀ v, live X v →
      let f := R (pair (packet M v) D.encode)
      f.length=14*length M m+33 ∧ answer M v f D≠[true] ∧ ∀ i<k, f≠r i

theorem repair (g : strong M m) (s : Crossing.contest R) (t : stage M X R k C r')
    (l : k≤Coast.Native.limit (length M m)) : uniformRest M X R C r' k := by
  obtain ⟨D,b,f⟩ := find g t l X.point
  have good (i) (e : i<k) : enforce M X (r' i) D :=
    transmit (t i e).2.2.2.1 (own X) (f _ e)
  refine ⟨D,b,good,fun i p h => ?_,fun v u => ?_⟩
  · exact (t i p).2.2.2.2.1 _ (own X) (by rw [h];exact f _ p)
  have no : ¬Coast.Good Shore.body Shore.width (packet M v) D.encode :=
    fun y => forbidden g v ((Shore.original _).mpr ⟨domain g v,_,by rw [len];exact b,y⟩)
  obtain ⟨width,h⟩ := (s _ (domain g v) D.encode).mp no
  have bad : answer M v (R (pair (packet M v) D.encode)) D≠[true] :=
    fun z => h ((Shore.applies ..).mpr ⟨domain g v,z⟩)
  exact ⟨width.trans (row_width g v),bad,fun i q t => bad (by rw [t]; exact good i q v u)⟩

def shared (M : TM j) (X : Face m) (k : ℕ) (C : ℕ → RawCircuit) (r : ℕ → Word) :=
  2^(m-2*k)≤((vertices X).image (packet M)).card ∧
    (∀ v, live X v → (matrix M v k C r).det=1) ∧
    (∀ u v, live X u → live X v → matrix M u k C r=matrix M v k C r) ∧
    ∀ i j, i<j → j<k → C i≠C j ∧ r i≠r j

theorem rectangle (g : strong M m) (s : Crossing.contest R) {A : RawCircuit}
    (b : cheap M m A) (l : k≤Coast.Native.limit (length M m)) :
    ∃ (X : Face m) (C : ℕ → RawCircuit) (r : ℕ → Word),
      C 0=A ∧ X.pins.card≤2*k ∧ stage M X R k C r ∧
      shared M X k C r ∧ uniformRest M X R C r k := by
  obtain ⟨Y,E,h,t,u,d⟩ := triangle g s A b (l.trans (Nat.le_succ _))
  exact ⟨Y,E,h,u,t,d,⟨volume _ _ t,fun _ v => det d v,fun _ _ v w => constant d v w,
    fun _ _ v w => distinguish d v w⟩,repair g s d l⟩

end Cube

end
end KnotRoundTrip.Next.OwnerRows
