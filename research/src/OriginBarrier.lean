import OriginRepair
import OriginRate

/-! Charge only errors relative to one chosen promise gap. The raw circuit is arbitrary. Either the queried word survives the upper layer or the circuit and the two compulsory error lists are jointly expensive. -/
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

variable {C : RawCircuit} {n b j : ℕ} {M : TM j} {x : Qualified M}

theorem pressure (held : Lock M x t b) (y : 0<length M x) (v : Time.ready j M≤length M x)
    (wf : C.WellFormed (width (packet M x).w))
    (gap : H (packet M x) B⊆A) (sub : A⊆B) (exc : fake M x t∉B) :
    b < 49152*(size (length M x) C (errors (packet M x) A B C))^2 := by
  obtain ⟨R,w,k,f⟩ := corrected wf sub
  have len := patch_price (Size.clock M x) y w k
  have big : b<penalty (length M x) R.encode.length := by
    apply lt_of_not_ge
    intro p
    exact exc (f.2 _ (target M x v held.time.2) (held.pair R (safe_band w f gap) p))
  have m : length M x+1≤size (length M x) C (errors (packet M x) A B C) := by
    unfold size
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have := Nat.pow_le_pow_left m 2
  unfold penalty at big
  omega

theorem adjacent_price (held : Lock M x t b) (y : 0<length M x)
    (v : Time.ready j M≤length M x)
    (wf : C.WellFormed (width (packet M x).w))
    (s : stable (packet M x) A) (depth : t<h) :
    b < 49152*(size (length M x) C
      (errors (packet M x) (layer (packet M x) A (h+1)) (layer (packet M x) A h) C))^2 :=
  pressure held y v wf Set.Subset.rfl (decreasing s h) (gone M x v held.time.2 depth)

theorem trial {G : RawCircuit} (held : Lock M x t b) (y : 0<length M x)
    (v : Time.ready j M≤length M x) (wf : G.WellFormed (width (packet M x).w))
    (s : candidate (packet M x) C)
    {R : ℕ → Bits → Prop} (l : follows (packet M x) (allowed C) R)
    (root : R h (fake M x t)) :
    supported M x C t h ∨
    b < 49152*(size (length M x) G
      (errors (packet M x) (trim (packet M x) (allowed C) R (h+1))
        (trim (packet M x) (allowed C) R h) G))^2 := by
  by_cases u : fake M x t ∈trim (packet M x) (allowed C) R h
  · exact .inl (follows_fakes v held.time.2 (law s) (u.2 h le_rfl root))
  apply Or.inr
  apply pressure held y v wf (adjacent (law s) l h) _ u
  exact fun z p => ⟨p.1,fun k e => p.2 k (by omega)⟩

def all_bands (M : TM j) (x : Qualified M) (t r : ℕ) :=
  ∀ (C : RawCircuit) (L U : Set Bits), C.WellFormed (width (packet M x).w) →
    H (packet M x) U ⊆ L → L⊆U → fake M x t∉U →
    r<baseCost C ∨ r<errors (packet M x) L U C

theorem bands_fixed {c d : ℕ} {T : ℕ → ℕ} (f : Fixed j M T c) (a : 2*c<d) :
    ∃ H, ∀ n≥H, n/2≤spare M T n ∧
      ∀ y : Bits, y.length=spare M T n →
      ∃ x : Qualified M, (family M).packet x=inputAt M T n y ∧ length M x=n ∧
        Lock M x (elapsed M T n-5) (Contest.allowance c n) ∧
        all_bands M x (elapsed M T n-5) (rate d n) := by
  obtain ⟨U,w⟩ := f.share
  obtain ⟨V,r⟩ := rate_bound f.positive a
  refine ⟨U+V+Time.ready j M+1,fun n l => ?_⟩
  obtain ⟨z,s⟩ := w _ (by omega : U≤n)
  refine ⟨z,fun y deg => ?_⟩
  obtain ⟨x,ext,len,held⟩ := s y deg
  refine ⟨x,ext,len,held,fun C L G wf gap sub exc => r n (by omega) _ _ ?_⟩
  have q := pressure held (by omega) (by omega) wf gap sub exc
  rw [len] at q
  exact q

end
end CoastlineQ.Own.Origin
