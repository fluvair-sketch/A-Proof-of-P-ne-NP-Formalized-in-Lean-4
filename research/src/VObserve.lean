import VSupport
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! The other colours are explicitly interpolated away. No
algebraic assumption at all is needed on the final decoder. -/
namespace KnotRoundTrip.Next.Cube
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [Fintype I]
variable {n : ℕ}

def total (k : I → ℕ) (alphabet : I → Finset K) :=
  ∑ i, ((alphabet i).card-1)*k i

def vanish (f : Reading K) (A : Finset K) (w : W) :=
  ∏ a ∈ A, (f w-a)

theorem interpolation (f : Reading K) (k : ℕ) (A : Finset K) (b : Low n k f) :
    Low n ((A.card*k:ℕ):ℤ) (vanish f A) := by
  have h := bundle (n:=n) A (fun a w => f w-a) (fun _ => k) (fun a _ =>
    subtract b (increase (constant _ _) (by omega)))
  rw [Finset.sum_const,smul_eq_mul] at h
  exact h

theorem selected (f : Reading K) (A : Finset K) (u v : W) (mem : f v∈A) :
    vanish f (A.erase (f u)) v≠0 ↔ f v=f u := by
  rw [vanish,Finset.prod_ne_zero_iff]
  constructor
  · intro h
    exact Classical.byContradiction fun ne => h (f v) (Finset.mem_erase.mpr ⟨ne,mem⟩) (sub_self _)
  · intro e a ha
    exact sub_ne_zero.mpr (e ▸ (Finset.mem_erase.mp ha).1.symm)

theorem isolate (f : I → Reading K) (k : I → ℕ) (A : I → Finset K)
    (bound : ∀ i, Low n (k i) (f i)) (mem : ∀ i w, w.length=n → f i w∈A i)
    (u : W) (size : u.length=n) :
    ∃ q : Reading K, Low n (total k A) q ∧ q u≠0 ∧
      ∀ w : W, w.length=n → (q w≠0 ↔ ∀ i, f i w=f i u) := by
  let v := fun i => vanish (f i) ((A i).erase (f i u))
  let q := fun w => ∏ i, v i w
  have bit (w : W) (l : w.length=n) : q w≠0 ↔ ∀ i, f i w=f i u := by
    rw [show q w=∏ i, v i w from rfl,Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ,forall_const,v,selected _ _ _ _ (mem _ w l)]
  refine ⟨q,bundle Finset.univ v (fun i => ((A i).card-1)*k i) ?_,
    (bit u size).mpr (fun _ => rfl),bit⟩
  intro i _
  have e := interpolation (f i) (k i) ((A i).erase (f i u)) (bound i)
  rw [Finset.card_erase_of_mem (mem i u size)] at e
  exact e

end
end KnotRoundTrip.Next.Cube
