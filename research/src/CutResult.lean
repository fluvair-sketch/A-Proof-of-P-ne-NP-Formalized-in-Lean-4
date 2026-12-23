import CutLabel

/-! Consequences on the same unmodified self packet. The public
middle board is an exact support compression and the challenge
rule is fixed before any of the codes are chosen. -/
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

open Overall (compress source)
variable {R : Bits → Bits} {T : ℕ → ℕ} {b c d : ℕ}
def fromBoard (R : Bits → Bits) (y : Bits) :=
  R (compress (source y))
theorem ever : (∃ R∈FP, Strategy.total (fromBoard R)) ↔ Complexity.P = NP := by
  rw [←Strategy.equivalent]
  constructor
  · rintro ⟨R,p,t⟩
    have f := mem_FP_comp Overall.fixed_fp p
    exact ⟨_,mem_FP_of_eq f (fun y => by rw [fromBoard,Overall.hit];rfl),t⟩
  rintro ⟨R,p,t⟩
  have f := mem_FP_comp (Elevator.Middle.col_fp false) p
  refine ⟨_,f,?_⟩
  have eq : fromBoard (R ∘ Elevator.Middle.col false)=R := by
    funext y
    rw [fromBoard,Overall.hit,Overall.fixed,Function.comp_apply,(Overall.actual _ _).1]
  rwa [eq]

def obstruction (D : TM k) (pad H : ℕ) :=
  let p := page D pad
  let V := pack D pad
  real D pad ∧ p∉Q ∧ all_fit p ∧
  (∃ S, Obstruction p S ∧ Shore.H p S (S.card-2)) ∧
  (∀ S : Finset Bits, (∀ r∈S, r.length=Shore.width p) → ¬Shore.fits p S → contains V (rule D) H S) ∧
  ∃ f : Label H → Bits, (∀ x, track D pad H x (f x)) ∧
    ∀ R : Bits → Bits, Strategy.total (fromBoard R) →
      let g := fun c => compress (source (pair p c))
      Function.Injective (g ∘ f) ∧
      ∀ x, reads V (rule D) H x (R (g (f x)))

set_option maxHeartbeats 1000000 in
theorem assemble (h : real D pad) (v : 1024≤(page D pad).length)
    (big : ready (fixedNativeDesc D) (page D pad).length H) :
    obstruction D pad H := by
  have a := window_ok h big
  obtain ⟨S,p,k,_⟩ := Shore.genuine h v
  obtain ⟨f,r⟩ := catalogue a
  refine ⟨h,no h,arbitrary h v,⟨S,p,k⟩,fun _ g l => forced a l g,f,r,fun R t => ?_⟩
  let g := fun c => compress (source (pair (page D pad) c))
  have l : correct D pad (R ∘ g) := hit_all (R:=fromBoard R) h t
  exact recovery (D:=D) (pad:=pad) (f:=f) r g R l
theorem growth (d₀ : D.DecidesInTime Q T) (t : BigO T (·^b)) (c d : ℕ) :
    ∃ cut, ∀ pad≥cut, obstruction D pad (c*(page D pad).length*((page D pad).length.size+1)^d) := by
  obtain ⟨z,p⟩ := cofinal d₀ t
  obtain ⟨n,u⟩ := later (fixedNativeDesc D) c d
  refine ⟨max z (2^n),fun pad h => ?_⟩
  obtain ⟨v,w⟩ := max_le_iff.mp h
  exact assemble (p pad v).1 (p pad v).2 (u _ (Stretch.grows D _ _ w))

theorem sampled (h : Complexity.P = NP) :
    ∃ R∈FP, Strategy.total (fromBoard R) ∧ ∃ (k b : ℕ) (D : TM k) (T : ℕ → ℕ),
      D.DecidesInTime Q T ∧ BigO T (·^b) ∧
      ∀ c d, ∃ cut, ∀ pad≥cut, obstruction D pad
        (c*(page D pad).length*((page D pad).length.size+1)^d) := by
  obtain ⟨R,f,g⟩ := ever.mpr h
  obtain ⟨b,k,D,U,p,t⟩ := Set.mem_iUnion.mp (reinforced h).1
  exact ⟨R,f,g,k,b,D,U,p,t,growth p t⟩

end
end KnotRoundTrip.Next.Shore.Cut
