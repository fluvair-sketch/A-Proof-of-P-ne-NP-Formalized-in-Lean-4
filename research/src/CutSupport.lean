import CutRelease
import CutDegree
import ConeSpectrum

/-! Reading the actual microsteps from EVERY support of nonzero
induced homology, without assuming that its chosen cycle survives
in the full row complex. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack rule)
variable {D : TM k} {pad : ℕ} {S : Finset Bits}

def forced_support (D : TM k) (pad H : ℕ) (S : Finset Bits) :=
  let V := pack D pad
  (∃ i∈S, start V i) ∧ contains V (rule D) H S ∧ (∃ y∈S, finish V H y) ∧
  ∀ j≤H, V.D.toTM.reachesIn j V.cfg (frame V j) ∧ V.D.toTM.step (frame V j)=some (frame V (j+1))

theorem support (w : Windows (pack D pad) (page D pad).length H)
    (l : Cone.subset (page D pad) S)
    (u : ¬Shore.fits (page D pad) S) : forced_support D pad H S := by
  obtain ⟨a,b⟩ := endpoints w u
  have v := forced w u l
  exact ⟨a,v,b,(complete v).2⟩

theorem minimal_away (h : Obstruction (page D pad) S) :
    Cone.tip (page D pad)∉S :=
  Cone.missing h (Cone.apex _).2

def signal (D : TM k) (pad H : ℕ) :=
  let p := page D pad
  obstruction D pad H ∧
  (∀ n, ¬Shore.H p (Cone.allRows p) n) ∧
  (∀ V, Cone.subset p V → ∀ n, Shore.H p V n → forced_support D pad H V) ∧
  (∃ S, Obstruction p S ∧ Shore.H p S (S.card-2) ∧
    forced_support D pad H S ∧ Cone.tip p∉S ∧
    (∀ n, ¬Shore.H p (insert (Cone.tip p) S) n) ∧
    ¬Shore.fits p (insert (Cone.tip p) S))

theorem literal (h : real D pad) (v : 1024≤(page D pad).length)
    (b : ready (fixedNativeDesc D) (page D pad).length H) : signal D pad H := by
  have k := window_ok h b
  have a := assemble h v b
  obtain ⟨S,o,u⟩ := a.2.2.2.1
  have t : ¬Shore.fits (page D pad) S := fun y => Cone.flat y _ u
  have l := support k o.rows t
  have g := (complete l.2.1).1
  obtain ⟨e,_,p,_,y⟩ := Cone.distinction o (by omega)
  exact ⟨a,Cone.whole _,fun V f n b => support k f (fun w => Cone.flat w n b),
    S,o,u,l,e,p,y⟩

theorem whole {T U : ℕ → ℕ} {a : ℕ} (d : D.DecidesInTime Q U) (t : BigO U (·^a))
    {α : ℝ} (p : α<3/2) (g : Slim.Time T α) :
    ∃ cut, ∀ pad≥cut, signal D pad (T (page D pad).length) := by
  obtain ⟨z,f⟩ := cofinal d t
  obtain ⟨m,u⟩ := eventually_paid (fixedNativeDesc D) (Slim.integer_bound p g)
  refine ⟨max z (2^m),fun pad e => ?_⟩
  obtain ⟨r,l⟩ := max_le_iff.mp e
  exact literal (f pad r).1 (f pad r).2 (u _ (Stretch.grows D _ _ l))

end
end KnotRoundTrip.Next.Shore.Cut
