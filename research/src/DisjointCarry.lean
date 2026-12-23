import DisjointFaces

/-! Flip the data bits in increasing order. The orientation of
an ordered pair determines which opposite clause may have to
retain the tag while one endpoint is already across. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

def dataAt (j : ℕ) : Data := fun i => decide (i<j)
def station (ρ : Data) (j : ℕ) : Table := fun i =>
  work (forward i) (ρ i) (dataAt j (src i)) (dataAt j (dst i))
def relay (ρ : Data) (j : ℕ) : Table := fun i =>
  after (forward i) (ρ i) (dataAt j (src i)) (dataAt j (dst i))
    (dataAt (j+1) (src i)) (dataAt (j+1) (dst i))
theorem advances (j : ℕ) (l : i<3*n) :
    possible (forward i) (dataAt j (src i)) (dataAt j (dst i))
      (dataAt (j+1) (src i)) (dataAt (j+1) (dst i))=true := by
  have k := (sites l).2.2.2
  rcases lt_or_gt_of_ne k with e|e
  · by_cases g : src i<j
    · simp [possible,forward,dataAt,e,g,show src i<j+1 by omega]
      omega
    by_cases k : src i<j+1 <;> simp [possible,forward,dataAt,e,g,k,show ¬dst i<j by omega,
      show ¬dst i<j+1 by omega]
  by_cases g : dst i<j
  · simp [possible,forward,dataAt,e,g,show ¬src i<dst i by omega,show dst i<j+1 by omega]
    omega
  by_cases k : dst i<j+1 <;> simp [possible,forward,dataAt,g,k,show ¬src i<dst i by omega,
    show ¬src i<j by omega,show ¬src i<j+1 by omega]
theorem ready_at (ρ : Data) (n j : ℕ) : holds n ρ (dataAt j) (station ρ j) := by
  intro i l
  apply regular
  have k := (sites l).2.2.2
  unfold dataAt forward
  split <;> simp_all <;> omega

theorem flip (n : ℕ) (W : Table) (j : ℕ) :
    Chambers.near (state n false (dataAt j) W) (state n false (dataAt (j+1)) W) := by
  refine ⟨X n j,fun i h => ?_⟩
  unfold state
  split
  · next k =>
    rw [xloc] at h
    rw [xloc] at k ⊢
    exact decide_eq_decide.mpr (by omega)
  rfl

theorem carry (e : 0<n) (h : hold n ρ f) (j : ℕ) :
    f (state n false (dataAt j) (station ρ j))=
      f (state n false (dataAt (j+1)) (station ρ (j+1))) := by
  have q (i) (l : i<3*n) := advancing _ (ρ i) _ _ _ _ (advances j l)
  have g : holds n ρ (dataAt (j+1)) (station ρ j) := fun i l => (q i l).1
  have p : sameBox n ρ (dataAt (j+1)) (station ρ j) (relay ρ j) := fun i l => (q i l).2.1
  have t : sameBox n ρ (dataAt (j+1)) (relay ρ j) (station ρ (j+1)) := fun i l => (q i l).2.2
  exact (h.2 _ _ (access e (ready_at _ _ _)) (access e g) (flip _ _ _)).trans
    ((across e h p).trans (across e h t))

theorem transit (e : 0<n) (h : hold n ρ f) (j : ℕ) :
    f (state n false (dataAt 0) (station ρ 0))=f (state n false (dataAt j) (station ρ j)) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih.trans (carry e h j)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
