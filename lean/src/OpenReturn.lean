import CutReturn
import StarDegree
import SeamCapacity
import ResidualFreedom

/-! The open decision problem, with no gluing or return at all, is
equivalent to both closed tests on one and the same reduction. The free
alternative panel also exists at each address on that reduction. -/
namespace BarrierRoundTrip.Cut
open Complexity LivePairs FixedTests SecondExchange
open Weave.OddCube (Filling Odd)
open Weave.Cauchy (encode)
open scoped Classical
noncomputable section

/-- The only open question per address is support. The diagonal
has already been removed and the sheet exchange corrected. -/
theorem read_cut (φ : SAT.CNF) (m : ℕ) (small : m ≤ φ.encode.length) (even : m%2=0)
    (a : W) (len : a.length=m) {f r : Filling} (hf : Odd f) (hr : Odd r) :
    let q := Static.root φ m
    let A := Static.main a
    let H := Stars.live (Static.pack φ m) a
    (turn f q A r = if H then J r else blank) ∧
    (aligned f q A r = if H then r else blank) ∧
    (turn f q A (turn f q A r) = aligned f q A r) ∧
    (encode (aligned f q A r) = encode r ↔ H) ∧
    (encode (DoublePass.pass f q A r) = encode r ↔ ¬H) ∧
    (Static.value q a = 1 ↔ ¬H) ∧ (Square 2 q A ↔ ¬H) := by
  have routes := address φ m small a len
  refine ⟨off routes hf r,opened routes hf r,second_lap routes hf r,
    (detects routes hf hr).2,(detects routes hf hr).1,?_,?_⟩
  · have sig := ((Static.full φ m small even).1 a len).2.2.2.2
    rw [Stars.support φ m small a len,sig]
    by_cases ok : TapeCuts.possible φ a <;> simp [ok]
  · rw [Stars.support φ m small a len]
    exact ((Static.full φ m small even).1 a len).2.2.2.1

/-- Keep the formula fixed, and remove all return edges and the Cauchy
transform. Selection of an isolated left vertex still captures Σ₂ᴾ. -/
theorem same_instance (T : Language) (h : T ∈ SigmaP 2) :
    ∃ g ∈ FP, ∀ x, let y := g x
      (x ∈ T ↔ y ∈ Stars.isolated) ∧ (x ∈ T ↔ y ∈ Static.scalar) ∧
      (x ∈ T ↔ y ∈ Static.named) ∧ y ∈ Static.released ∧
      ∀ a : W, Stars.vertex y a →
        let q := Static.base y
        let A := Static.main a
        Routes q A (Stars.live y a) ∧ Static.valid y a ∧
        Square 2 q (Static.other a) ∧
        (Static.value q a = 1 ↔ ¬Stars.live y a) ∧
        (aligned K15Code.f q A K15Code.f =
          if Stars.live y a then K15Code.f else blank) := by
  obtain ⟨m,φ,hm,hφ,size,ok⟩ := AddressNormal.construct T h
  refine ⟨_,Static.pack_fp hφ hm,fun x => ?_⟩
  obtain ⟨_,even,small⟩ := size x
  obtain ⟨s,n,r,_⟩ := Static.comparison (φ x) (m x) small even
  have work : x ∈ T ↔ Static.wins (φ x) (m x) := ok x
  refine ⟨work.trans (Stars.packed (φ x) _ small).symm,work.trans s.symm,
    work.trans n.symm,r,fun a v => ?_⟩
  have len := (Stars.fixed_length (φ x) (m x) a).mp v
  have both := read_cut (φ x) _ small even a len odd_k15 odd_k15
  rw [Static.base_pack]
  exact ⟨address (φ x) _ small a len,(Static.valid_iff _ _ small even _).mpr len,
    ((Static.full _ _ small even).1 a len).2.2.1,both.2.2.2.2.2.1,both.2.1⟩

theorem memory {q : Query} {A : Panel 7} {H : Prop} (h : Routes q A H) (hit : H) {f : Filling} (hf : Odd f)
    (Y : Type) [Fintype Y] :
    storage (DoublePass.pass f q A) Y ↔ 81 ≤ Fintype.card Y := by
  have eq : DoublePass.pass f q A = merged f := by
    funext r
    rw [fused h hf,ite_eq_left hit]
  rw [eq,minimum hf]

theorem still_hard :
    Static.Complete Stars.isolated ∧
    (Stars.isolated ∈ P ↔ P = NP) ∧
    (Stars.isolated ∈ NP ↔ NP = coNP) ∧
    (Stars.isolated ≤ₚ Static.released ↔ NP = coNP) ∧
    (Stars.isolated ∈ P ↔ Static.RoundTrip) :=
  ⟨Stars.complete,Static.decision_iff Stars.complete,Static.collapse_iff Stars.complete,
    Release.recompile Stars.complete,(Static.decision_iff Stars.complete).trans
      Static.roundtrip_iff.symm⟩

end
end BarrierRoundTrip.Cut

#print axioms BarrierRoundTrip.Cut.read_cut
#print axioms BarrierRoundTrip.Cut.same_instance
#print axioms BarrierRoundTrip.Cut.memory
#print axioms BarrierRoundTrip.Cut.still_hard
