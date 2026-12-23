import FeedbackParallel
import Mathlib.LinearAlgebra.Matrix.Block

/-! No fixed point is postulated. The literal failed rows and the successive original codes generate a unitriangular minor, with a one exactly on every diagonal price-tested failure. Uniformity concerns the two update routines, not an extra witness assumed for the whole minor. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

def agenda (A R : W → W) (p : W) : ℕ → List W
  | 0 => []
  | k+1 => let t := agenda A R p k
           defend R p (print A p t) :: t
def codeAt (A R : W → W) (p : W) (k : ℕ) := print A p (agenda A R p k)
def rowAt (A R : W → W) (p : W) (k : ℕ) := defend R p (codeAt A R p k)
theorem order (A R : W → W) (p : W) (k : ℕ) : (agenda A R p k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [agenda,ih]
theorem before (A R : W → W) (p : W) (d : i<j) : rowAt A R p i∈agenda A R p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change rowAt A R p i∈rowAt A R p j :: agenda A R p j
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ d) with q|rfl
    · exact List.mem_cons_of_mem _ (ih q)
    exact List.mem_cons_self ..
theorem build (h : eligible p) (a : chooses A) (s : Crossing.contest R)
    (l : i ≤ Coast.Native.limit p.length) :
    widthOK p (agenda A R p i) ∧ (agenda A R p i).Nodup := by
  induction i with
  | zero => simp [agenda,widthOK]
  | succ i ih =>
    obtain ⟨u,d⟩ := ih (by omega)
    obtain ⟨_,t,_,m⟩ := away h a s u (by rw [order];omega)
    refine ⟨?_,List.nodup_cons.mpr ⟨m,d⟩⟩
    intro y g
    rcases List.mem_cons.mp g with rfl|e
    · exact t
    exact u y e

theorem release (h : eligible p) (a : chooses A) (s : Crossing.contest R)
    (l : i ≤ Coast.Native.limit p.length) :
    (codeAt A R p i).length≤p.length^3 ∧
    (rowAt A R p i).length=Shore.width p ∧
    ¬demand p (codeAt A R p i) (rowAt A R p i) ∧
    ∀ j < i, demand p (codeAt A R p i) (rowAt A R p j) := by
  obtain ⟨v,_⟩ := build h a s l
  obtain ⟨u,t,m,_⟩ := away h a s v (by rw [order];exact l)
  exact ⟨u.1,t,m,fun _ g => u.2 _ (before _ _ _ g)⟩

def failure (A R : W → W) (p : W) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if demand p (codeAt A R p i) (rowAt A R p j) then 0 else 1
theorem determinant (h : eligible p) (a : chooses A) (s : Crossing.contest R)
    (l : n≤Coast.Native.limit p.length+1) : (failure A R p n).det=1 := by
  have h' (i : Fin n) := release h a s (by omega : i.val≤Coast.Native.limit p.length)
  have tri : (failure A R p n).IsUpperTriangular := by
    intro i j d
    exact ite_eq_left ((h' i).2.2.2 _ d)
  rw [Matrix.det_of_isUpperTriangular tri]
  exact Finset.prod_eq_one (fun i _ => ite_eq_right (h' i).2.2.1)

theorem archive (h : eligible p) (a : chooses A) (s : Crossing.contest R) :
    let n := Coast.Native.limit p.length
    (agenda A R p (n+1)).length=n+1 ∧ (agenda A R p (n+1)).Nodup ∧
    widthOK p (agenda A R p (n+1)) ∧ (failure A R p (n+1)).det=1 := by
  intro n
  obtain ⟨v,u⟩ := build h a s (show n≤Coast.Native.limit p.length from le_rfl)
  obtain ⟨_,t,_,f⟩ := away h a s v (by rw [order])
  refine ⟨order ..,List.nodup_cons.mpr ⟨f,u⟩,?_,determinant h a s le_rfl⟩
  intro y e
  rcases List.mem_cons.mp e with rfl|g
  · exact t
  exact v y g

end Native

end
end KnotRoundTrip.Next.Feedback
