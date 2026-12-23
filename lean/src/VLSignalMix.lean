import VLSignalInventory
import Mathlib.Data.ZMod.Basic

/-!
A fixed precision suffices on any finite box if histories may use
different multiplicities. We count the complete finite space of
multiplicities. No independence assumption about table errors is used.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay
variable {U : Type} [Fintype U] {k : ℕ}

abbrev Copies (U : Type) (k : ℕ) := U → ZMod (2^k)
def live (V : U → Prop) := Finset.univ.filter V

def sumMap (V : U → Prop) (k : ℕ) : Copies U k →ₗ[ℤ] ZMod (2^k) where
  toFun x := ∑ i∈live V, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' z x := by simp [Finset.smul_sum]

def weight (V : U → Prop) (a : Copies U k) := ∑ i∈live V, (a i).val

def history (V : U → Prop) (a : Copies U k) : Run 6 where
  replay := ⟨Fintype.card U,fun i => (a ((Fintype.equivFin U).symm i)).val • (1:Square 6)⟩
  fast := ⟨Fintype.card U,fun i =>
    let x := (Fintype.equivFin U).symm i
    (a x).val • slice V x⟩

theorem weighted_run (V : U → Prop) (a : Copies U k) :
    DefectBill.change (history V a)=delta (weight V a) := by
  let f := (Fintype.equivFin U).symm
  have h : DefectBill.change (history V a) =
      ∑ u : U,(a u).val • (slice V u-1) := by
    change (∑ i, (a (f i)).val • slice V (f i))-
      (∑ i, (a (f i)).val • (1:Square 6))=_
    rw [← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    exact Equiv.sum_comp f (fun u => (a u).val • (slice V u-1))
  have item (i : U) : (a i).val • (slice V i-1) =
      if V i then (a i).val • delta 1 else 0 := by
    by_cases e : V i <;> simp [slice,e,exchange]
  rw [h]
  simp_rw [item]
  rw [← Finset.sum_filter,← Finset.sum_smul]
  change weight V a • delta 1=delta (weight V a)
  ext i j
  simp [delta,Matrix.smul_apply,nsmul_eq_mul]

theorem mod_zero (V : U → Prop) (a : Copies U k) :
    (2:ℕ)^(k+1)∣2*weight V a ↔ a∈LinearMap.ker (sumMap V k) := by
  rw [pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℕ)≠0),← ZMod.natCast_eq_zero_iff,
    LinearMap.mem_ker]
  simp only [weight,Nat.cast_sum,ZMod.natCast_zmod_val,sumMap,LinearMap.coe_mk,AddHom.coe_mk]

theorem onto (V : U → Prop) (yes : ∃ i,V i) (k : ℕ) : Function.Surjective (sumMap V k) := by
  obtain ⟨i,h⟩ := yes
  intro z
  have mem : i∈live V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  refine ⟨fun j => if j=i then z else 0,?_⟩
  change (∑ j∈live V, if j=i then z else 0)=z
  simp [mem]

def cheap (V : U → Prop) (k : ℕ) :=
  {a : Copies U k | IsLeast (costs false true (k+1) (history V a)) ((k+1)*64)}

theorem point (V : U → Prop) (a : Copies U k) (hq : 6≤k) :
    IsLeast (costs false true (k+1) (history V a)) ((k+1)*64+
      if a∈LinearMap.ker (sumMap V k) then 0 else 1) := by
  have y := periodic (weighted_run V a) (show 7≤k+1 by omega) false true
  simpa only [mod_zero,Bool.false_eq_true,ite_false] using y

theorem equal (V : U → Prop) (hq : 6≤k) :
    cheap V k=↑(LinearMap.ker (sumMap V k)) := by
  ext a
  have y := point V a hq
  change IsLeast _ _ ↔ a∈LinearMap.ker (sumMap V k)
  by_cases e : a∈LinearMap.ker (sumMap V k)
  · rw [ite_eq_left e,add_zero] at y
    exact iff_of_true y e
  · rw [ite_eq_right e] at y
    exact iff_of_false (fun s => Nat.succ_ne_self _ (IsLeast.unique y s)) e

theorem frequency (V : U → Prop) (hq : 6≤k) :
    Nat.card (cheap V k) * (if ∃ i,V i then 2^k else 1) = (2^k)^Fintype.card U := by
  have count := Residue.count (sumMap V k)
  have all : Nat.card (Copies U k)=(2^k)^Fintype.card U := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]
  rw [all] at count
  rw [equal V hq]
  change Nat.card (LinearMap.ker (sumMap V k)) * _ = _
  by_cases h : ∃ i,V i
  · rw [ite_eq_left h]
    have e := LinearMap.range_eq_top.mpr (onto V h k)
    have v : Nat.card (LinearMap.range (sumMap V k))=2^k := by
      rw [e,Nat.card_congr (Submodule.topEquiv).toEquiv,Nat.card_eq_fintype_card,ZMod.card]
    rwa [v] at count
  · rw [ite_eq_right h,mul_one]
    have z : sumMap V k=0 := by
      have n (i : U) : ¬V i := fun e => h ⟨i,e⟩
      ext x;simp [sumMap,live,n]
    rw [z,LinearMap.ker_zero,Nat.card_congr (Submodule.topEquiv).toEquiv]
    exact all

end
end VerifierLift.Signal
