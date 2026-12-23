import FWQuantSwap
import FWQuantCount
import FWQuantNames

/-! A fixed map from two original row names to a single merged
    comparison, even allowing all names, cannot force an excess at
    large scales. Fix the page, history and map before choosing the book. -/
namespace FinalWeave.QuantRows
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own
open PNP.Replay (Slot Book Run Accurate)
open Paid (Vec)
open Mask (mass)
open QuantCount (directions)
open QuantSwap (solves)
open scoped Classical
noncomputable section
variable {E u J : ℕ} {S U : Finset (Slot E)} {i j k : Slot E}
    {ι : Type}

theorem smaller (r : Run E) (inside : S ⊆ U) (si : i∈S) (sj : j∉S)
    (uj : j∈U) (uk : k∉U) (wide : 2≤E)
    (D : Finset ι) (size : D.card < 3*2^(2^E-3)) (x y : ι → Vec E) :
    ∃ w : Book E, w.run=r ∧ (∀ q, Accurate w q ∧ w.total q=q*2^E) ∧
      ∀ a∈D, mass (x a)=0 → mass (y a)=0 → solves w S U (x a) (y a) := by
  have num := QuantCount.count inside si sj uj uk wide
  let delta := fun a => x a-y a
  have gap : ¬directions S U ⊆ D.image delta := by
    intro cover
    exact size.not_ge (num.ge.trans ((Finset.card_le_card cover).trans Finset.card_image_le))
  obtain ⟨v,bad,away⟩ := Finset.not_subset.mp gap
  obtain ⟨B,same,fee,test⟩ := QuantDirection.escape r inside si sj uj v (QuantCount.mem.mp bad)
  exact ⟨B,same,fee,fun a h left right => (test _ _ left right).mpr (fun e =>
    away (Finset.mem_image.mpr ⟨a,h,e⟩))⟩

theorem row_gap (b : Port.Board (3*u)) (pos : 0<J) (large : 100*J≤u)
    (scale : b.page.length=J*2^u) :
    2*Shore.width b.page ≤ 2^(3*u)-3 := by
  have bound := Cube.ring_count pos large scale
  have big : 4 ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤u)
  have many := Nat.mul_le_mul_left (2*Shore.width b.page) big
  omega

def cheap (r : Run E) (w : Book E) := w.run=r ∧ ∀ q, Accurate w q ∧ w.total q=q*2^E

def handles (p : Bits) (S U : Finset (Slot E)) (x y : Bits → Bits → Vec E) (w : Book E) :=
  ∀ a b : Bits, a.length=Shore.width p → b.length=Shore.width p →
    mass (x a b)=0 → mass (y a b)=0 → solves w S U (x a b) (y a b)

theorem any_length (r : Run E) (inside : S ⊆ U) (si : i∈S) (sj : j∉S)
    (uj : j∈U) (uk : k∉U) (wide : 2≤E) (l : ℕ)
    (gap : 2*l ≤ 2^E-3) (x y : Bits → Bits → Vec E) :
    ∃ w : Book E, cheap r w ∧ ∀ a b : Bits, a.length=l → b.length=l →
      mass (x a b)=0 → mass (y a b)=0 → solves w S U (x a b) (y a b) := by
  let W := Coast.Native.words l
  have size : (W ×ˢ W).card < 3*2^(2^E-3) := by
    rw [Finset.card_product,show W.card=2^l from Cylinder.card l,
      ←pow_add,←two_mul]
    have low := Nat.pow_le_pow_right (by decide : 0<2) gap
    have high := Nat.two_pow_pos (2^E-3)
    omega
  obtain ⟨B,eq,fee,all⟩ := smaller r inside si sj uj uk wide (W ×ˢ W) size
    (fun pair => x pair.1 pair.2) (fun pair => y pair.1 pair.2)
  exact ⟨B,⟨eq,fee⟩,fun a b h g => all (a,b) (Finset.mem_product.mpr
    ⟨(Coast.Native.words_iff l a).mpr h,(Coast.Native.words_iff l b).mpr g⟩)⟩

theorem any_map (r : Run E) (inside : S ⊆ U) (si : i∈S) (sj : j∉S)
    (uj : j∈U) (uk : k∉U) (wide : 2≤E) (p : Bits)
    (gap : 2*Shore.width p ≤ 2^E-3) (x y : Bits → Bits → Vec E) :
    ∃ w : Book E, cheap r w ∧ handles p S U x y w :=
  any_length r inside si sj uj uk wide (Shore.width p) gap x y

/-- If the same book must work for every map then even the constant
    maps suffice to expose the contradiction. The two orders differ. -/
theorem order (r : Run E) (inside : S ⊆ U) (si : i∈S) (sj : j∉S)
    (uj : j∈U) (uk : k∉U) (wide : 2≤E) (p : Bits)
    (gap : 2*Shore.width p ≤ 2^E-3) :
    (∀ x y, ∃ w, cheap r w ∧ handles p S U x y w) ∧
    ¬∃ w, cheap r w ∧ ∀ x y, handles p S U x y w := by
  refine ⟨any_map r inside si sj uj uk wide p gap,?_⟩
  rintro ⟨w,⟨_,pay⟩,all⟩
  obtain ⟨ok,fee⟩ := pay (4*E)
  obtain ⟨v,_,⟨x,y,hx,hy,eq⟩,none⟩ := QuantSwap.trap inside si sj uj uk wide le_rfl ok fee.le
  let z := List.replicate (Shore.width p) false
  have len : z.length=Shore.width p := List.length_replicate
  exact none _ _ eq (all (fun _ _ => x) (fun _ _ => y) z z len len hx.1 hy.1)

end
end FinalWeave.QuantRows
#print axioms FinalWeave.QuantRows.smaller
#print axioms FinalWeave.QuantRows.row_gap
#print axioms FinalWeave.QuantRows.any_length
#print axioms FinalWeave.QuantRows.any_map
#print axioms FinalWeave.QuantRows.order
