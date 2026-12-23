import KeepLink

/-! The upper time boundary point is not part of the KEEP slice.
Removing it this way leaves a literal deformation retraction,
including every spare low time digit. -/
namespace KnotRoundTrip.Next.Shore.Paired
open Complexity Complexity.SAT Complexity.TM
open Coast.Native (decodeTrialBits trialBitLength deadline N wires consistentB_correct)
open Pick (desc arity splice tag date later right timeWord testRow node instant)
open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {n w t i j m : ℕ} {x y z r s c : Bits} {φ ψ : CNF}
  {a : TotalAssignment} {b : Bool} {p q : Space}

open Pick (view inject)
theorem take (e : Blend.echo (total φ ψ) 0 b s) (f : φ.Is3CNF) (g : ψ.Is3CNF)
    (u : p∈locus φ ψ s) : view (0:ℝ) (total φ ψ) p∈cube (φ++ψ) := by
  obtain ⟨r,k⟩ := Pick.frames (total φ ψ)
  exact Pick.from_clock k (three f g) ((slice e k f g).mp u).1

theorem put (e : Blend.echo (total φ ψ) 0 b s) (f : φ.Is3CNF) (g : ψ.Is3CNF)
    (u : p∈cube (φ++ψ)) : inject (0:ℝ) (total φ ψ) p∈locus φ ψ s := by
  obtain ⟨r,k⟩ := Pick.frames (total φ ψ)
  exact (slice e k f g).mpr ⟨Pick.to_clock k (three f g) u,by simp [inject]⟩
theorem stay (e : Blend.echo (total φ ψ) 0 b s) (f : φ.Is3CNF) (g : ψ.Is3CNF)
    (u : p∈locus φ ψ s) (v : unit q) (m : Chambers.Geo.between p
      (inject 0 (total φ ψ) (view (0:ℝ) (total φ ψ) p)) q) :
    q∈locus φ ψ s := by
  obtain ⟨r,k⟩ := Pick.frames (total φ ψ)
  obtain ⟨t,h⟩ := (slice e k f g).mp u
  exact (slice e k f g).mpr ⟨Pick.shift k (three f g) t v m,
    (m 0 (by simp [inject,h])).trans h⟩

def out (e : Blend.echo (total φ ψ) 0 b s) (f : φ.Is3CNF) (g : ψ.Is3CNF) :
    C(↥(locus φ ψ s),↥(cube (φ++ψ))) :=
  ⟨fun p => ⟨_,take e f g p.2⟩,((Pick.view_c _).comp continuous_subtype_val).subtype_mk _⟩
def back (e : Blend.echo (total φ ψ) 0 b s) (f : φ.Is3CNF) (g : ψ.Is3CNF) :
    C(↥(cube (φ++ψ)),↥(locus φ ψ s)) :=
  ⟨fun p => ⟨_,put e f g p.2⟩,((Pick.inject_c _).comp continuous_subtype_val).subtype_mk _⟩
def equivalent (e : Blend.echo (total φ ψ) 0 b s) (f : φ.Is3CNF) (g : ψ.Is3CNF) :
    ↥(locus φ ψ s) ≃ₕ ↥(cube (φ++ψ)) where
  toFun := out e f g
  invFun := back e f g
  left_inv := by
    symm
    let X := ↥(locus φ ψ s)
    let h := (back e f g).comp (out e f g)
    have v : Continuous (fun x : I×X => (h x.2).val) :=
      continuous_subtype_val.comp (h.continuous.comp continuous_snd)
    refine Flags.sweep (fun x : I×X => Chambers.Geo.line x.2.val (h x.2).val x.1)
      (Flags.line_c (continuous_subtype_val.comp continuous_snd) v continuous_fst)
      ?_ (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
    rintro ⟨t,p⟩
    obtain ⟨q,m⟩ := Chambers.Geo.along p.2.1 (h p).2.1 t
    exact stay e f g p.2 q m
  right_inv := by
    have u : (out e f g).comp (back e f g)=ContinuousMap.id _ :=
      ContinuousMap.ext fun p => Subtype.ext (Pick.back p.2)
    rw [u]

end
end KnotRoundTrip.Next.Shore.Paired
