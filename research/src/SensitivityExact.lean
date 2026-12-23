import SensitivityBound

/-! An exact minimax statement on original finite tickets.
Any total solution-valued return hitting both components incurs
a jump of 8n+1 bits. A genuine retraction meets this bound. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

theorem actual_near (t : target (page n) true x) (g : target (page n) true y)
    (d : distance n x y=1) : Chambers.near (Assignment.get x) (Assignment.get y) := by
  unfold distance hamming at d
  obtain ⟨j,h⟩ := Finset.card_eq_one.mp d
  have k (x : Bits) (t : target (page n) true x) (i : ℕ) (l : size (page n)≤ i) :
      Assignment.get x i=false := by
    have s : x.length≤ i := (ThreeSAT.witness_length_le _ _ t.1).trans l
    simp [Assignment.get,s]
  refine ⟨j,fun i v => ?_⟩
  by_cases l : i<size (page n)
  · by_contra p
    have u : i∈changes n (Assignment.get x) (Assignment.get y) :=
      mem_filter.mpr ⟨mem_range.mpr l,p⟩
    rw [h] at u;exact v (mem_singleton.mp u)
  exact (k x t i (le_of_not_gt l)).trans (k y g i (le_of_not_gt l)).symm

def budget (n : ℕ) (R : Bits → Bits) (k : ℕ) :=
  ∀ x y, target (page n) true x → target (page n) true y →
    distance n x y=1 → distance n (R x) (R y)≤k

theorem sharp (e : 0<n) : budget n (action n) (8*n+1) := by
  intro x y t p h
  rw [action,action,compare]
  exact bound e (actual_near t p h) (exact t) (exact p)
theorem only (e : 0<n) (h : solves n R) (v : seesBoth n R) (b : budget n R k) :
    8*n+1≤k := by
  obtain ⟨x,y,_,_,p,q,t,l⟩ := unavoidable e h v
  exact l.trans (b x y p q t)

theorem optimum (e : 0<n) :
    (∃ R, restorer n R ∧ budget n R k) ↔ 8*n+1≤k := by
  constructor
  · rintro ⟨R,⟨h,v⟩,b⟩
    exact only e h (two e v) b
  intro t
  exact ⟨_,restores e,fun x y u v j => (sharp e x y u v j).trans t⟩

theorem weak_optimum (e : 0<n) :
    (∃ R, solves n R ∧ seesBoth n R ∧ budget n R k) ↔ 8*n+1≤k := by
  constructor
  · rintro ⟨R,h,v,b⟩
    exact only e h v b
  intro t
  exact ⟨_,(restores e).1,two e (restores e).2,fun x y u v j => (sharp e x y u v j).trans t⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
