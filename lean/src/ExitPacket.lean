import ExitInvariant
import QuantPressure
import ShoreBoundary

/-! No abstract packet, link, or supply hypothesis is assumed.
These are the original finite self packets of the native compiler. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactDomain_own)
variable {D : TM k}

def pack (D : TM k) (pad : ℕ) : Packet :=
  ⟨fixedNativeDesc D,span D pad,lengthBound D pad,rawCompilerCheckpoint D (suffix pad),
    nativeTrialDecodeState _⟩
theorem codec (h : real D pad) : Stop.Codec (pack D pad) := by
  refine ⟨(negative h).stateFits,fun q => ?_⟩
  change nativeTrialDecodeState (fixedNativeDesc D) q.val=some q
  unfold nativeTrialDecodeState
  split
  · exact congrArg some (Fin.ext rfl)
  next v => exact (v q.isLt).elim
theorem marker_init (x : Bits) (i : ℕ) :
    (Tape.init (x.map Γ.ofBool)).cells i=Γ.start → i=0 :=
  fun h => by by_contra p;exact Tape.init_ofBool_cells_ne_start x i (by omega) h

theorem enter (D : TM k) (pad : ℕ) : entry (pack D pad) (rule D) := by
  have v := starts D (suffix pad)
  refine ⟨v.1,v.2,fun x => ?_⟩
  let d := fixedNativeDesc D
  let l := (encodeDesc d++suffix pad).length.bits
  cases x with
  | work i => exact marker_init l i
  | out i => exact marker_init (pair (encodeDesc d) l) i
theorem impossible (h : real D pad) :
    ¬Binary.works (pack D pad) (page D pad).length := by
  rintro ⟨C,hc,v⟩
  apply no h
  refine (original _).mpr ⟨uniformCompactDomain_own _ _,C.encode,hc.2,fun r len =>
    (applies _ _ _).mpr ⟨uniformCompactDomain_own _ _,?_⟩⟩
  exact (worker _ _ _ _).trans (congrArg (fun b => [b]) (v r (len.trans (packet_length D pad))))

theorem reaches {U : ℕ → ℕ} {a : ℕ} (d : D.DecidesInTime Q U) (t : BigO U (·^a)) (n : ℕ) :
    ∃ pad, real D pad ∧ n≤(page D pad).length := by
  obtain ⟨j,p⟩ := cofinal d t
  let pad := max j (2^n)
  refine ⟨pad,(p pad (le_max_left _ _)).1,?_⟩
  have v : n<(selfPadded (nativePackedCompilerTM D) pad).length.size := by
    rw [selfPadded,List.length_append,List.length_replicate]
    exact Nat.lt_size.mpr ((le_max_right _ _).trans (Nat.le_add_left _ _))
  rw [page,selfPacket,pair_length,Nat.size_eq_bits_len]
  omega

end
end KnotRoundTrip.Next.Shore.Verdict
