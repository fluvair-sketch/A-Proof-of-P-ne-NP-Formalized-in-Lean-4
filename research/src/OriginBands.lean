import OriginLayers

/-! Adjacent locally pruned levels form a valid interval of solutions. A circuit may disagree with a precise implementation on the whole difference band. Only actually printed, full-width query words are tested. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

def fits (P : Packet) (C : RawCircuit) (L U : Set Bits) :=
  ∀ z : Bits, z.length=width P.w → (z∈L → z∈allowed C) ∧ (z∈allowed C → z∈U)
def Code (P : Packet) (C : RawCircuit) (L U : Set Bits) :=
  C.WellFormed (width P.w) ∧ fits P C L U

theorem printed (p : z∈H P S) : z.length=width P.w := by
  change Forced P S z at p
  cases p <;> exact KnotRoundTrip.Next.Coast.Native.fixed _ _ _

theorem enough {C : RawCircuit} (fit : fits P C A B) (guard : H P B⊆A) :
    stable P (allowed C) := by
  intro y b
  apply (fit _ (printed b)).1
  apply guard
  change Forced P (allowed C) y at b
  cases b with
  | seed r a g d t => exact Forced.seed r a g d t
  | step r t m a v g d h p =>
    exact Forced.step r t m a v g d h
      (change_prior p (fun _ _ k => (fit _ (KnotRoundTrip.Next.Coast.Native.fixed _ _ _)).2 k))
theorem admissible {C : RawCircuit} (c : Code P C A B) (g : H P B⊆A) :
    candidate P C := by
  have k := (reference _ _).mp (enough c.2 g)
  rw [Backward.encoded] at k
  exact ⟨c.1,k⟩

variable {R : ℕ → Bits → Prop}
theorem adjacent (d : stable P A) (l : follows P A R) (h : ℕ) :
    H P (trim P A R h) ⊆ trim P A R (h+1) := by
  intro y t
  have sub : trim P A R h⊆A := fun _ k => k.1
  have base : y∈A := d (mono _ sub t)
  refine ⟨base,?_⟩
  change Forced P (trim P A R h) y at t
  intro k b a
  cases k with
  | zero => exact base
  | succ k =>
    cases t with
    | seed r z g f v => exact Forced.seed r z g f v
    | step r t m z v g f p old =>
      have raw : prior (view P A) t m z v=true := change_prior old (fun _ _ k => k.1)
      have rel := l k r t m z v g f p raw a
      exact Forced.step r t m z v g f p (change_prior old
        (fun i h v => v.2 k (by omega) (rel i h)))
theorem permitted (d : stable P A) (l : follows P A R) (h : ℕ) {G : RawCircuit}
    (c : Code P G (trim P A R (h+1)) (trim P A R h)) : candidate P G :=
  admissible c (adjacent d l h)
theorem permission {C : RawCircuit} (d : Code P C (layer P A (h+1)) (layer P A h)) :
    candidate P C := admissible d (Set.Subset.refl _)

theorem exists_gap (P : Packet) (A : Set Bits) (h : ℕ) :
    (∃ S, layer P A (h+1)⊆S ∧ S⊆layer P A h ∧ stable P S) ↔
      layer P A (h+1)⊆layer P A h := by
  refine ⟨fun ⟨_,p,q,_⟩ => p.trans q,fun g => ⟨_,g,Set.Subset.refl _,g⟩⟩

end
end CoastlineQ.Own.Origin
