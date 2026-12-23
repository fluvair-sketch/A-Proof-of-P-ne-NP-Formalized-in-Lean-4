import OriginMarginal

/-! Each second-address index provides a disjoint set of forced mistakes, with both addresses fitted, on different tapes. An error count on whole input strings needs no probability assumption. -/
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

variable {C : RawCircuit} {n j c d : ℕ} {M : TM j} {x : Qualified M}
def bothTapes (P : Packet) (C : RawCircuit) : Finset Bits :=
  (Finset.range (2^P.w)).biUnion (fun b => badAt P b C)
theorem separated (u : P.D.w<P.w) (C : RawCircuit) :
    (bothTapes P C).card = ∑ b ∈ Finset.range (2^P.w), (badAt P b C).card := by
  apply Finset.card_biUnion
  intro i v j w ne
  apply Finset.disjoint_left.mpr
  intro z a b
  exact ne (slice_unique u (Finset.mem_range.mp v) (Finset.mem_range.mp w)
    (bad_iff.mp a).1 (bad_iff.mp b).1)
theorem located (u : z∈bothTapes P C) :
    ∃ r : Bus.Reading P.D P.w, (Board P.D P.w).bits r=z ∧
      Function.Injective r.a ∧ r.a 1=mate (Own.index (r.a 1)) (r.a 0) ∧
      ¬(z∈allowed C ↔ truth P z) := by
  obtain ⟨b,f,v⟩ := Finset.mem_biUnion.mp u
  obtain ⟨s,e⟩ := bad_iff.mp v
  obtain ⟨r,w,k,d,h⟩ := shape_of_slice (Finset.mem_range.mp f) s
  exact ⟨r,w,k,by rw [d];exact h,e⟩

theorem aggregate {m : ℕ} (s : P.D.w<P.w)
    (h : ∀ b<2^P.w, m < (badAt P b C).card) :
    2^P.w*(m+1) ≤ (bothTapes P C).card := by
  rw [separated s]
  have q := Finset.sum_le_sum (s:=Finset.range (2^P.w))
    (f:=fun _ => m+1) (g:=fun b => (badAt P b C).card) (fun _ k => h _ (Finset.mem_range.mp k))
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using q

def dispersed (P : Packet) (m : ℕ) :=
  ∀ C : RawCircuit, C.WellFormed (width P.w) → baseCost C≤m →
    (∀ b<2^P.w, m < (badAt P b C).card) ∧ 2^P.w*(m+1)≤(bothTapes P C).card

theorem budget {B m : ℕ} (held : Lock M x t B) (l : 0<length M x)
    (v : 128*(m+256*length M x*(m+1))^2≤B) :
    dispersed (packet M x) m := by
  intro C w g
  have p (b) (s : b<2^(packet M x).w) : m<(badAt (packet M x) b C).card := by
    by_contra! e
    apply Nat.not_le_of_lt (per_anchor held l s w)
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add g
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right e 1))) _)) v
  exact ⟨p,aggregate (Own.legal M x).1.fit p⟩

theorem exp_budget (p : 0<c) (a : 2*c<d) :
    ∃ H, ∀ n≥H, 128*(rate d n+256*n*(rate d n+1))^2≤Contest.allowance c n := by
  obtain ⟨H,h⟩ := rate_bound p a
  refine ⟨H,fun n l => le_of_not_gt fun e => ?_⟩
  have r := h n l (rate d n) (rate d n)
    (e.trans_le (Nat.mul_le_mul_right _ (by decide)))
  omega

theorem uniform_errors {T : ℕ → ℕ} (fixed : Fixed j M T c) (a : 2*c<d) :
    ∃ N, ∀ n≥N, n/2≤spare M T n ∧
      ∀ y : Bits, y.length=spare M T n →
        ∃ x : Qualified M, (family M).packet x=inputAt M T n y ∧ length M x=n ∧
          Lock M x (elapsed M T n-5) (Contest.allowance c n) ∧
          dispersed (packet M x) (rate d n) := by
  obtain ⟨J,e⟩ := exp_budget fixed.positive a
  obtain ⟨K,p⟩ := fixed.share
  refine ⟨J+K+1,fun n l => ?_⟩
  obtain ⟨r,f⟩ := p n (by omega)
  refine ⟨r,fun y t => ?_⟩
  obtain ⟨x,v,h,u⟩ := f y t
  exact ⟨x,v,h,u,budget u (by omega) (by rw [h];exact e n (by omega))⟩

end
end CoastlineQ.Own.Origin
