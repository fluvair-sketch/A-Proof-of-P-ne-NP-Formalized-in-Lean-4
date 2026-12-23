import FibreControls

/-! A common first motion works on all nonempty fibres, even
before knowing whether the last fibre has a witness. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start challenge)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

def control (z : Bits) (d : Slot) (i : ℕ) :=
  if i=port z 2 then omegaBit d else if i=port z 5 then beta d else alpha d
def latch (z : Bits) : Set ℕ := {port z 2}
def ends (z : Bits) : Set ℕ := {port z 5,port z 6}
theorem first (z : Bits) : latch z⊆front z := by simp [latch,front]
theorem last (z : Bits) : ends z⊆front z := by simp [ends,front]

theorem mode (h : ok z d u) (r : V⊆latch z) :
    ok z d (stamp V (control z d) u) := by
  obtain ⟨q,v,⟨a,b,c,e⟩,g⟩ := state.mp h
  have y := r.trans (first _)
  have same (i) (m : i≠2) :
      data z (stamp V (control z d) u) i=data z u i := by
    apply ite_eq_right
    intro k;have w : port z i=port z 2 := r k
    exact m (by unfold port at w;omega)
  have k : data z (stamp V (control z d) u) 2=
      if port z 2∈V then omegaBit d else data z u 2 := by
    change (if port z 2∈V then control z d (port z 2) else data z u 2)=_
    rw [control,ite_eq_left rfl]
  refine state.mpr ⟨previous y q,keep y v,?_,
    guarded y g (fun t => (same 5 (by decide)).trans t) (fun t => (same 6 (by decide)).trans t)⟩
  rw [sets,k,same 5 (by decide),same 6 (by decide)]
  split <;> grind

theorem current (r : V⊆ends z) (u : TotalAssignment) :
    data z (stamp V (control z d) u) 2=data z u 2 := by
  apply ite_eq_right
  intro k
  have v : port z 2=port z 5 ∨ port z 2=port z 6 := r k
  unfold port at v;omega
theorem settings (z : Bits) (d : Slot) (V : Set ℕ) (u : TotalAssignment) :
    data z (stamp V (control z d) u) 5=(if port z 5∈V then beta d else data z u 5) ∧
    data z (stamp V (control z d) u) 6=(if port z 6∈V then alpha d else data z u 6) := by
  have e (i) : data z (stamp V (control z d) u) i =
      if port z i∈V then control z d (port z i) else data z u i := rfl
  rw [e 5,e 6]
  simp [control,port]
  exact ⟨rfl,rfl⟩

theorem finish (h : ok z d u) (k : marked z d u) (r : V⊆ends z) :
    ok z d (stamp V (control z d) u) ∧ marked z d (stamp V (control z d) u) := by
  obtain ⟨q,v,⟨a,b,c,e⟩,g⟩ := state.mp h
  have y := r.trans (last _)
  obtain ⟨f,l⟩ := settings z d V u
  have j : beta d=true → data z u 5=true := by
    simp only [beta,Bool.and_eq_true,Bool.not_eq_true']
    exact fun p => e p.1 (c p.2)
  refine ⟨state.mpr ⟨previous y q,keep y v,?_,guarded y g ?_ ?_⟩,(current r _).trans k⟩
  · rw [sets,current r u,l,f]
    unfold marked at k
    have w : d.mode=false → data z u 2=true → beta d=true := by
      intro x t;unfold beta;rw [x,←k,t];rfl
    split_ifs <;> grind
  · rw [f];split <;> grind
  rw [l];split <;> grind
theorem marked_now (z : Bits) (d : Slot) (u : TotalAssignment) :
    marked z d (stamp (latch z) (control z d) u) := by
  unfold marked
  change (if port z 2∈latch z then control z d (port z 2) else data z u 2)=_
  simp [latch,control]
theorem done (k : marked z d u) : normalized z d (stamp (ends z) (control z d) u) := by
  obtain ⟨a,b⟩ := settings z d (ends z) u
  exact ⟨(current (Set.Subset.refl _) _).trans k,by simpa [ends] using a,by simpa [ends] using b⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
