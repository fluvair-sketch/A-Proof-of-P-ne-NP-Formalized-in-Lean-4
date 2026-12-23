import ScopeLift

/-! One public word. Its read instruction is the project's P language, and its odd coordinates exactly represent the three-position questions. Width is recovered from the semantic columns, not supplied as another argument. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open Overall (compress known supported)
open Elevator.Middle (asks)
def live (φ : CNF) := ∃ a, CNF.evalTotal a φ=true
def board (n : ℕ) (φ : CNF) : W := compress (raw n φ).encode
def middle (φ : CNF) := board (width φ) φ
theorem live_iff (n : ℕ) (h : φ.Is3CNF) :
    (raw n φ).encode∈ThreeSAT.language ↔ live φ := by
  rw [ThreeSAT.encode_mem_language_iff,and_iff_right (typed n h),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact ⟨fun ⟨a,v⟩ => ⟨_,((actual _ _ _).mp v).1⟩,fun ⟨_,v⟩ => ⟨_,accepts v _⟩⟩
theorem verdict (n : ℕ) (h : φ.Is3CNF) : asks (board n φ) ↔ live φ := by
  rw [board,Overall.verdict,live_iff _ h]
theorem inquiry (h : φ.Is3CNF) (t : Probe n) :
    known (board n φ) (site t) true ↔ reaches φ t := by
  rw [board,Overall.recovers,Overall.semantic (typed n h),literalize]

theorem lower (h : φ.Is3CNF) (p : 0<n) (k : live φ) :
    volume n ≤ Overall.N (board n φ) := by
  rw [board,Overall.scale,←full p]
  by_contra! a
  have m := Overall.invisible ((live_iff n h).mpr k) (site (last p)) (by omega) true
  exact blocked φ p ((inquiry h _).mp ((Overall.recovers _ _ _).mpr m))

theorem far {a : TotalAssignment} (r : limit n φ) (h : CNF.evalTotal a φ=true)
    (l : volume n ≤ i) (b : Bool) :
    CNF.evalTotal (Function.update (off a) i b) (raw n φ)=true := by
  rw [actual]
  constructor
  · rw [r _ a,h]
    intro j k
    have u : 2*j≠i := by have := room n;omega
    exact (Function.update_of_ne u _ _).trans (congrFun (old_merge _ _) j)
  intro t g
  rw [Function.update_of_ne ((below t).trans_le l).ne,site,off,odd_merge] at g
  contradiction
theorem upper (h : φ.Is3CNF) (r : limit n φ) (k : live φ) :
    Overall.N (board n φ)≤volume n := by
  rw [board,Overall.scale]
  apply Overall.least ((live_iff n h).mpr k)
  obtain ⟨a,p⟩ := k
  intro i t b
  rw [Overall.semantic (typed n h)]
  exact ⟨Function.update (off a) i b,far r p t b,Function.update_self _ _ _⟩
theorem measured (h : φ.Is3CNF) (k : live φ) :
    Overall.N (middle φ)=volume (width φ) :=
  le_antisymm (upper h (spans φ).2 k) (lower h (spans φ).1 k)
theorem length (h : φ.Is3CNF) (k : live φ) :
    (middle φ).length=12+48*(width φ)^3 := by
  have t := measured h k
  rw [middle,board,Overall.scale,space] at t
  rw [middle,board,Overall.word_size,t]
  omega
theorem dead (h : φ.Is3CNF) (k : ¬live φ) : middle φ = Overall.dead :=
  Overall.no (mt (live_iff _ h).mp k)

end
end KnotRoundTrip.Next.Scope
