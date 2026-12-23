import OwnCubeOriginTrade

/-! Retain any eight old rows unchanged. The number d of
independent choices can be kept polynomial in N even if the
core is much larger. Use half for the variable part and half
as the distance to be crossed on a return. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Bundle (stride)
variable {p : Bits} {K n : ℕ} {V : Finset Bits}

def dimension (p : Bits) := min ((forcedSet p).card/4) (p.length^6)

structure Rates (p : Bits) (K n : ℕ) : Prop where
  many : 2≤n
  fee : stride p<n/2
  room : 2*n+8≤(forcedSet p).card
  cap : n≤p.length^6
  cost : p.length^6≤5*K*n
  states : p.length^6≤20*K*(n/2-stride p)
  travel : p.length^7≤10*K*((n-n/2)*Shore.width p)

theorem rate_at (valid : p∈Shore.dom) (pos : 0<K) (big : 64*K≤p.length)
    (cap : p.length^6≤K*(forcedSet p).card) : Rates p K (dimension p) := by
  let N := p.length
  let M := (forcedSet p).card
  let d := dimension p
  have wide : 64*K≤N^3 := big.trans (Nat.le_self_pow (by decide) _)
  have strong : 64*N^3≤M := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      K*(64*N^3)=64*K*N^3 := by ring
      _≤N^3*N^3 := Nat.mul_le_mul_right _ wide
      _=N^6 := by ring
      _≤K*M := cap
  have lo : 16*N^3≤d := by
    apply le_min
    · omega
    calc
      16*N^3 ≤ N^3*N^3 := Nat.mul_le_mul_right _ (by omega)
      _=N^6 := by ring
  have short : d≤M/4 := min_le_left ..
  have upper : d≤N^6 := min_le_right ..
  have lower : N^6≤5*K*d := by
    by_cases h : M/4≤N^6
    · have e : d=M/4 := min_eq_left h
      exact cap.trans ((Nat.mul_le_mul_left K (show M≤5*d by omega)).trans_eq (by ring))
    have e : d=N^6 := min_eq_right (le_of_not_ge h)
    rw [e];exact Nat.le_mul_of_pos_left _ (by positivity)
  have spare : stride p=2*N^3+2 := rfl
  refine ⟨by change 2≤d;omega,by change stride p<d/2;omega,by change 2*d+8≤M;omega,
    upper,lower,?_,?_⟩
  · exact lower.trans ((Nat.mul_le_mul_left (5*K)
      (show d≤4*(d/2-stride p) by omega)).trans_eq (by change _=20*K*(d/2-stride p);ring))
  have test : N≤Shore.width p := by rw [Crossing.dim valid,trialBitLength];unfold N;omega
  calc
    N^7=N^6*N := by ring
    _ ≤ (5*K*d)*Shore.width p := Nat.mul_le_mul lower test
    _ ≤ 5*K*(2*(d-d/2))*Shore.width p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 10*K*((d-d/2)*Shore.width p) := by ring

def Preserves (P : Pairs p n) (V : Finset Bits) := ∀ i b, P.row i b∉V

theorem reserve_eight (rates : Rates p K n) (fixed : V⊆forcedSet p) (eight : V.card≤8) :
    ∃ P : Pairs p n, Preserves P V := by
  have cap : Fintype.card (Fin n × Bool)≤Fintype.card ↥(forcedSet p \ V) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm]
    have count := Finset.card_sdiff_add_card_eq_card fixed
    have room := rates.room
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cap
  refine ⟨⟨fun i b => (f (i,b)).val,fun i b => (Finset.mem_sdiff.mp (f (i,b)).property).1,
    fun i a j b eq => Prod.mk.inj (f.injective (Subtype.ext eq))⟩,fun i b =>
      (Finset.mem_sdiff.mp (f (i,b)).property).2⟩

theorem Preserves.through {P : Pairs p n} (keep : Preserves P V) {T : Finset Bits}
    (core : Core p T) (fixed : V⊆forcedSet p) (x : Pairs.Input n) (i : Fin n) :
    V⊆(P.full x i T).toFinset := by
  intro z h
  exact List.mem_toFinset.mpr (((P.facet x i core).exactSet z).mpr
    ⟨all_cores core (fixed h),fun e => keep i _ (e ▸ h)⟩)

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.rate_at
#print axioms CoastlineQ.Own.Cube.OriginCut.reserve_eight
#print axioms CoastlineQ.Own.Cube.OriginCut.Preserves.through
