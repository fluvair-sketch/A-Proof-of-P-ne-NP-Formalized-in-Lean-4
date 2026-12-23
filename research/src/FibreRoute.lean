import FibreClear

/-! Concatenate the four stages in the same observation fibre.
Each argument supplies a continuous family for every starting
point, not just a separate path for each pair of vertices. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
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

def latched (z : Bits) (d : Slot) (u : TotalAssignment) := ok z d u ∧ marked z d u

theorem header (f : Continuous F) (g : ∀ x, F x∈full z d) :
    ∃ G, travel (full z d) F G ∧ ∀ x, G x∈space (quiet z d) := by
  let L := paint (latch z) (control z d) ∘ F
  let H := paint (ends z) (control z d) ∘ L
  have a : travel (full z d) F L := painted f g (fun _ h _ k => mode h k)
  have p (x) : L x∈space (latched z d) :=
    arrival (g x) (fun _ w => ⟨mode w (Set.Subset.refl _),marked_now _ _ _⟩)
  have b : travel (space (latched z d)) L H := painted a.end_at.1 p
    (fun _ h _ k => finish h.1 h.2 k)
  refine ⟨H,a.trans (narrowed b (fun _ w => w.1)),fun x => ?_⟩
  exact arrival (p x) (fun _ h => ⟨(finish h.1 h.2 (Set.Subset.refl _)).1,done h.2⟩)

theorem passed (e : d≠peak) (h : middle z d u)
    (r : V⊆lamp z (!(beta d))) :
    middle z d (stamp V (ink d) u) := by
  have l : V⊆lamp z (order (beta d) true) := r
  refine ⟨next e h.1 l (fun _ => h.2),fun i p => ?_⟩
  rcases activate (r:=true) (d:=d) (u:=u) l i with b|b
  · exact b.trans (h.2 _ p)
  exact b.2

theorem sweep (e : d≠peak) (f : Continuous F) (g : ∀ x, F x∈space (quiet z d)) :
    ∃ G, travel (full z d) F G ∧ ∀ x, G x∈space (settled z d) := by
  let L := paint (lamp z (beta d)) (ink d) ∘ F
  let H := paint (lamp z (!(beta d))) (ink d) ∘ L
  have t : travel (space (quiet z d)) F L := painted f g
    (fun _ h _ k => next (r:=false) e h k (by simp))
  have a (x) : L x∈space (middle z d) := arrival (g x) (fun _ => first_round e)
  have b : travel (space (middle z d)) L H := painted t.end_at.1 a
    (fun _ h _ k => passed e h k)
  exact ⟨H,(narrowed t (B:=ok z d) (fun _ h => h.1)).trans
    (narrowed b (fun _ h => h.1.1)),fun x => arrival (a x) (fun _ => second_round e)⟩

theorem route (e : d≠peak) :
    ∃ F : ↥(full z d) → Space, travel (full z d) Subtype.val F ∧
      ∀ p, F p∈space (settled z d) := by
  obtain ⟨L,t,p⟩ := header (z:=z) (d:=d) continuous_subtype_val (fun u : ↥(full z d) => u.2)
  obtain ⟨G,k,v⟩ := sweep e t.end_at.1 p
  exact ⟨G,t.trans k,v⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
