import LFinal

/-! A different experiment: put the two *actual bill increments*
into a common connector, with no division by q. Both increments use
the same replacement matrix. Since the first exponent is negative,
the resulting commutator is conjugate to an inverse. -/
namespace KnotRoundTrip.Next.JointLink.Bills
open Complexity BarrierRoundTrip
open Positive.Lap (ledger mask precision fullPrice losses missed cheaper)
open Stars (W)
open PNP.Replay PNP.ArithmeticTransfer
open scoped Classical
noncomputable section

def initialChange (f : W → W) (x : W) (q : ℕ) : ℤ :=
  ((ledger f x).first.price q:ℤ)-(q:ℤ)*2^(3*Shores.span x)
def finalChange (f : W → W) (x : W) (q : ℕ) : ℤ := (ledger f x).second.price q
def weight (f : W → W) (x : W) (q : ℕ) := q*(mask f x).card

theorem signed (f : W → W) (x : W) (q : ℕ) :
    initialChange f x q= -(weight f x q:ℤ) ∧
    finalChange f x q=(weight f x q:ℤ) ∧
    initialChange f x q+finalChange f x q=0 ∧
    (ledger f x).total q=q*2^(3*Shores.span x) := by
  have le : (mask f x).card≤2^(3*Shores.span x) :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨l,r,t⟩ := LapPrice.bills (mask f x) q
  rw [initialChange,finalChange,ledger,l,r,t,weight,Nat.cast_mul,Nat.cast_sub le]
  push_cast
  refine ⟨by ring,rfl,by ring,rfl⟩

variable {G : Type} [Group G]
def raw (X F : G) (f : W → W) (x : W) (q : ℕ) :=
  X^(initialChange f x q)*F*X^(finalChange f x q)*F⁻¹

theorem rebase (X F : G) (f : W → W) (x : W) (q : ℕ) :
    raw X F f x q=(X^(weight f x q))⁻¹*(Artin.tie (X^(weight f x q)) F)⁻¹*X^(weight f x q) := by
  obtain ⟨h,g,_⟩ := signed f x q
  rw [raw,h,g,zpow_neg,zpow_natCast,Artin.tie]
  group

theorem detection (f : W → W) (x : W) (q r : ℕ) :
    (raw x0 (Artin.lock x0 y0 r) f x q=1 ↔ weight f x q=0) ∧
    (raw x0 1 f x q=1) := by
  obtain ⟨h,g,e,_⟩ := signed f x q
  refine ⟨?_,by rw [raw,h,g,zpow_neg];group⟩
  let m := weight f x q
  rw [rebase,← (witness m r).1]
  change (x0^m)⁻¹*(Artin.loop x0 y0 m r)⁻¹*x0^m=1 ↔ _
  constructor
  · intro t
    have u : (Artin.loop x0 y0 m r)⁻¹=1 := by
      calc
        _ = x0^m*((x0^m)⁻¹*(Artin.loop x0 y0 m r)⁻¹*x0^m)*(x0^m)⁻¹ := by group
        _ = _ := by rw [t];group
    exact inv_eq_one.mp u
  intro t;rw [t];group

theorem exact (s : PNP.Weaving.Supply) (f : W → W) (x : W) (r : ℕ) :
    let u := LapPrice.joint s (ledger f x)
    let q := precision x
    u.precise q ∧ u.charge q=fullPrice x ∧
    (raw x0 (Artin.lock x0 y0 r) f x q≠1 ↔ u.first.price q<fullPrice x) ∧
    (raw x0 (Artin.lock x0 y0 r) f x q≠1 ↔ x∈missed f) ∧
    (raw x0 1 f x q=1) ∧
    (∀ v : Joint s (Shores.span x), v.precise q → u.charge q ≤ v.charge q) := by
  obtain ⟨a,h,t,_,u⟩ := Positive.Lap.source_settlement s f x
  have e : raw x0 (Artin.lock x0 y0 r) f x (precision x)≠1 ↔ x∈missed f := by
    rw [Ne,(detection f x _ r).1,weight,Positive.Lap.counts,← Positive.Lap.has_loss]
    have p : 0<precision x := by unfold precision Shores.span;omega
    rw [Nat.mul_eq_zero,or_iff_right p.ne'];omega
  exact ⟨a,h,e.trans t.symm,e,(detection _ _ _ r).2,u⟩

theorem open_bound (r : ℕ) :
    (∀ f∈FP, ∃ x, raw x0 (Artin.lock x0 y0 r) f x (precision x)≠1) ↔ P≠NP := by
  rw [← Positive.Lap.criterion.2]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  apply exists_congr
  intro x
  change _ ↔ (ledger f x).first.price (precision x)<fullPrice x
  rw [Positive.Lap.strict_on_first,Ne,(detection _ _ _ r).1,weight,Positive.Lap.counts,
    ← Positive.Lap.has_loss]
  have p : 0<precision x := by unfold precision Shores.span;omega
  rw [Nat.mul_eq_zero,or_iff_right p.ne'];omega

end
end KnotRoundTrip.Next.JointLink.Bills
