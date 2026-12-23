import MotionTrace

/-! The two restrictions of the third weaving, evaluated at any
actual checkpoint of any deterministic read-only input head.
The number of steps and work usage are unrestricted. -/
namespace KnotRoundTrip.Next.Motion
open Complexity
open BarrierRoundTrip.Stars (W)
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)
variable {x y : W} {t i j n m : ℕ}

open Finset
def extent (x : W) (t : ℕ) := (range t).sup (head M x)
def width (x : W) (t : ℕ) := min x.length (extent M x t)
def first (x : W) (i t : ℕ) := head M x t=i+1 ∧ ∀ j<t, head M x j ≤ i

theorem start (x : W) : head M x 0=0 := rfl
theorem mile (h : i<head M x t) : ∃ j≤t, head M x j=i+1 := by
  induction t with
  | zero => rw [start] at h;omega
  | succ t ih =>
    by_cases q : i<head M x t
    · obtain ⟨j,l,u⟩ := ih q
      exact ⟨j,by omega,u⟩
    have v := walks M x t
    exact ⟨_,le_rfl,by omega⟩

theorem upper (r : j<t) : head M x j≤extent M x t :=
  le_sup (f:=head M x) (mem_range.mpr r)
theorem covers (l : i<extent M x t) : ∃ j<t, head M x j=i+1 := by
  by_contra! r
  apply l.not_ge
  refine Finset.sup_le_iff.mpr fun j p => ?_
  by_contra! g
  obtain ⟨u,q,r0⟩ := mile M g
  exact r u (q.trans_lt (mem_range.mp p)) r0

theorem knows (h : history M x y t) (n : x.length=y.length) :
    x.take (width M x t)=y.take (width M x t) := by
  refine List.ext_getElem (by simp [n]) ?_
  intro i l p
  have v : i<width M x t ∧ i<x.length := by simpa using l
  have e := v.1.trans_le (min_le_right _ _)
  obtain ⟨j,q,s⟩ := covers M e
  have d := h j q.le
  have a : head M y j=i+1 := d.1.2.1.symm.trans s
  have r := d.2 q
  rw [symbol M s v.2,symbol M a (v.2.trans_eq n)] at r
  simpa only [List.getElem_take] using Cache.equal_bit r

theorem records (n : x.length=y.length)
    (e : x.take (width M x t)=y.take (width M x t)) : history M x y t := by
  by_cases l : x.length≤extent M x t
  · have s : width M x t=x.length := min_eq_left l
    rw [s,List.take_length,n,List.take_length] at e
    subst y
    exact fun _ _ => ⟨⟨rfl,rfl,rfl,rfl⟩,fun _ => rfl⟩
  rw [width,min_eq_right (le_of_not_ge l)] at e
  exact agree M e (le_of_not_ge l) (by omega) (fun _ r => upper M r)

theorem intersection (S : Set W) (x : W) (t : ℕ) :
    compatible M S x t={y | y∈S ∧ x.length=y.length ∧
      x.take (width M x t)=y.take (width M x t)} := by
  ext y
  exact ⟨fun h => ⟨h.1,h.2.1,knows M h.2.2 h.2.1⟩,
    fun h => ⟨h.1,h.2.1,records M h.2.1 h.2.2⟩⟩

theorem new_bit (h : first M x i t) (l : i<x.length) :
    width M x t=i ∧ width M x (t+1)=i+1 := by
  have a : extent M x t ≤ i := Finset.sup_le_iff.mpr fun j q => h.2 j (mem_range.mp q)
  have b : i≤extent M x t := by
    cases t with
    | zero => have e := h.1;rw [start] at e;omega
    | succ j =>
      have v : head M x j≤extent M x (j+1) := upper M (Nat.lt_succ_self j)
      have e := h.1
      have u := walks M x j;omega
  have u : extent M x (t+1) ≤ i+1 := by
    refine Finset.sup_le_iff.mpr fun j q => ?_
    rcases (Nat.le_of_lt_succ (mem_range.mp q)).eq_or_lt with r|r
    · rw [r,h.1]
    exact le_trans (h.2 _ r) (Nat.le_succ _)
  have c : i+1≤extent M x (t+1) := h.1.symm.trans_le (upper M (Nat.lt_succ_self _))
  rw [width,width,min_eq_right (by omega),min_eq_right (by omega)];omega
end
end KnotRoundTrip.Next.Motion
