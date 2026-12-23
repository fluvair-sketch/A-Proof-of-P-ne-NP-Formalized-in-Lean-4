import CubeExact
import OwnBareNegative

/-! Bring back the actual well-formed centre.  A rejecting owner packet
has a cubic reservoir of these slots. A centre passing all chosen rows
cannot be treated as an extra one-fault slot. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own CoastlineQ.Own.Port PNP.Replay
open PNPBlueprint.FixedAlternation
open Feedback.Native
open scoped Classical
noncomputable section
variable {E j pad K : ℕ} {M : TM j} {q : PNP.Transfer.Reader}

structure Native (M : TM j) (pad : ℕ) (b : Board E) : Prop where
  page : b.page=Shore.page M pad
  center : ∃ B : RawCircuit, Bare.original M pad B ∧ B.encode=b.base
  times : ∃ t : Slot E → ℕ, Function.Injective t ∧
    ∀ i, Slice.Decoded (Select.packet M pad) (t i) (b.row i)

theorem make_board {D : Finset ℕ} {B : RawCircuit} {s : ℕ → ℕ}
    {G : ℕ → RawCircuit} {row : ℕ → W}
    (data : Bare.Data M pad D B s G row) (large : 2^E≤D.card) :
    ∃ b : Board E, Native M pad b ∧ b.base=B.encode ∧
      ∃ a : Slot E → ℕ, (∀ i, a i∈D) ∧ ∀ i, b.row i=row (a i) := by
  let a : Slot E → ℕ := fun i => (D.equivFin.symm (Fin.castLE large i)).val
  have mem (i : Slot E) : a i∈D := (D.equivFin.symm (Fin.castLE large i)).property
  have inj : Function.Injective a := by
    intro i k e
    have u := D.equivFin.symm.injective (Subtype.ext e :
      D.equivFin.symm (Fin.castLE large i)=D.equivFin.symm (Fin.castLE large k))
    exact Fin.ext (congrArg (@Fin.val D.card) u)
  let b : Board E := {
    page := Shore.page M pad
    valid := NativeSafety.uniformCompactDomain_own M pad
    codes := fun i => G (a i)
    base := B.encode
    site := fun i => s (a i)
    row := fun i => row (a i)
    short := fun i => (data.one _ (mem i)).1.2
    formed := fun i => by
      rw [←Shore.time_level]
      exact (data.one _ (mem i)).1.1
    single := fun i => (data.one _ (mem i)).2.1
    sites := fun i k e => inj (data.family.inj (mem i) (mem k) e)
    distinct := fun i k e => inj (data.rows (mem i) (mem k) e)
    width := fun i => (data.one _ (mem i)).2.2.1
    exactRow := fun i => (data.one _ (mem i)).2.2.2.1 }
  exact ⟨b,⟨rfl,⟨B,data.formed,rfl⟩,a,inj,fun i => (data.one _ (mem i)).2.2.2.2⟩,
    rfl,a,mem,fun _ => rfl⟩

theorem cold_board {x : Qualified M} (cold : Bare.Cold M x K)
    (pos : 0<K) (wide : K*2^E≤(Shore.page M x.val).length^3) :
    ∃ b : Board E, Native M x.val b ∧ clear b ∧ b.page∉Shore.Q ∧ ¬full b b.base ∧
      ∃ B, B.encode=b.base ∧ Bare.Controls (Select.packet M x.val) (fun _ => False) B := by
  obtain ⟨D,B,s,G,r,_,bound,_,data,ctrl,pass,_⟩ := cold
  obtain ⟨b,real,eq,a,mem,reg⟩ :=
    make_board data (Nat.le_of_mul_le_mul_left (wide.trans bound) pos)
  have no : b.page∉Shore.Q := real.page.symm ▸ Shore.no x.property
  refine ⟨b,real,fun i => ?_,no,fun g => no ((Shore.original _).mpr ⟨g.1,_,g.2⟩),
    B,eq.symm,ctrl⟩
  exact (Shore.applies ..).mpr ⟨b.valid,by rw [real.page,eq,reg]; exact pass _ (mem i)⟩

theorem warm {b : Board E} (g : Bare.Center M pad b) :
    Native M pad b ∧ clear b ∧ full b b.base := by
  obtain ⟨B,low,eq,yes⟩ := g.yes
  have h : full b b.base := eq ▸ yes
  exact ⟨⟨g.page,⟨B,low,eq⟩,g.real⟩,fun i => h.2.2 _ (b.width i),h⟩

end
end KnotRoundTrip.Next.Saturation
