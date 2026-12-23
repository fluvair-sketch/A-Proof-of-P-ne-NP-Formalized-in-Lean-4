import WAddress
import Mathlib.Data.Nat.Sqrt

/-! A lower bound for the number of actual witness words, *not*
for the number of addresses. The address bits are already included
in the used-variable count. At most eight more bits need freezing. -/
namespace KnotRoundTrip.Next.Volume
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Built allowed)
open Stars (W)
open Shores (span)
open VerifierLift.Area (used Bin wordGet)
open scoped Classical
noncomputable section
variable {x y p w : W}

def exponent (y : W) := (pairFst y).length+1-(Nat.sqrt (pairFst y).length+8)
def full (y p : W) :=
  keySet ((pairFst y).length+1) fun u =>
    u.length=(pairFst y).length+1 ∧ ThreeSAT.Witness (pairFst y) u ∧ p<+:u

theorem fit {v : W} :
    v∈full y p ↔ v.length=(pairFst y).length+1 ∧ ThreeSAT.Witness (pairFst y) v ∧ p<+:v := by
  rw [full,mem_keySet]
  exact ⟨And.right,fun h => ⟨h.1.le,h⟩⟩

theorem growth (b : Built x y) :
    (span x)^2 ≤ exponent y ∧ y.length≤4*exponent y := by
  obtain ⟨a,u,_⟩ := Thread.unique b
  have length : y.length=2*(pairFst y).length+2+span x := by
    have t := congrArg List.length u.1
    rw [pair_length,List.length_replicate,(b.2.1 _).mp u.1] at t
    exact t.symm
  let L := (pairFst y).length
  let n := span x
  have s : n^2+16*n≤L := size b
  have p : 6≤n := by unfold n span;omega
  have low : n≤Nat.sqrt L := Nat.le_sqrt'.mpr (by omega)
  have high := Nat.sqrt_le' L
  have k : n^2 + Nat.sqrt L + 7 ≤ L := by
    by_cases h : Nat.sqrt L≤n+8
    · omega
    nlinarith
  have q : 5*Nat.sqrt L ≤ L+7 := by
    nlinarith [sq_nonneg ((2:ℤ)*(Nat.sqrt L:ℤ)-5)]
  change n^2 ≤ L+1-(Nat.sqrt L+8) ∧ y.length≤4*(L+1-(Nat.sqrt L+8))
  change y.length=2*L+2+n at length
  omega

theorem room (b : Built x y) (width : p.length=8+span x)
    (sat : ThreeSAT.Witness (pairFst y) w) (start : p<+:w) :
    2^(exponent y)≤(full y p).card := by
  obtain ⟨⟨φ,code,l,ok⟩,legal⟩ := sat
  let L := (pairFst y).length
  let B := used φ ∪ Finset.range 8
  have k : B.card≤Nat.sqrt L+8 := by
    have bound : (used φ).card≤Nat.sqrt L :=
      Nat.le_sqrt'.mpr ((VerifierLift.Area.area φ).trans_eq (congrArg List.length code.symm))
    exact (Finset.card_union_le _ _).trans (by rw [Finset.card_range];omega)
  have freeze (i : ℕ) (less : i<p.length) : i∈B := by
    by_cases h : i<8
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr h)
    have v := needed b code (i-8) (by omega)
    rw [Nat.add_sub_of_le (by omega : 8 ≤ i)] at v
    exact Finset.mem_union_left _ v
  let mix := fun (u : Bin (L+1)) (i : Fin (L+1)) =>
    if i.val∈B then Assignment.get w i.val else u i
  let emit := fun u => List.ofFn (mix u)
  have same (u : Bin (L+1)) (i : ℕ) (m : i∈B) :
      Assignment.get (emit u) i=Assignment.get w i := by
    by_cases h : i<L+1
    · exact (wordGet (mix u) ⟨i,h⟩).trans (ite_eq_left m)
    have z : w.length≤L+1 := l
    have size : (emit u).length=L+1 := List.length_ofFn
    simp only [Assignment.get,List.getElem?_eq_none (show (emit u).length ≤ i by omega),
      List.getElem?_eq_none (show w.length ≤ i by omega)]
  have pass (u : Bin (L+1)) : emit u∈full y p := by
    have ht : (emit u).length=L+1 := List.length_ofFn
    have bound : p.length≤L+1 := start.length_le.trans l
    refine fit.mpr ⟨ht,⟨⟨φ,code,ht.le,?_⟩,legal⟩,?_⟩
    · exact (VerifierLift.Area.agree _ w (emit u)
        (fun j a => same u j (Finset.mem_union_left _ a))).trans ok
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · rw [List.length_take,ht,min_eq_left bound]
    intro i hi hj
    have e := same u i (freeze _ hi)
    obtain ⟨t,rfl⟩ := start
    have h : i<(emit u).length := hi.trans_le (by omega)
    rw [Assignment.get,List.getElem?_eq_getElem h,Assignment.get,
      List.getElem?_append_left hi,List.getElem?_eq_getElem hi,Option.getD_some,Option.getD_some] at e
    rw [List.getElem_take]
    exact e.symm
  let code' : Bin (L+1) → (↥B → Bool) × ↥(full y p) :=
    fun u => (fun i => Assignment.get (List.ofFn u) i.val,⟨emit u,pass u⟩)
  have inj : Function.Injective code' := by
    intro u v e
    funext i
    by_cases h : i.val∈B
    · exact (wordGet u i).symm.trans
        ((congrFun (congrArg Prod.fst e) ⟨i.val,h⟩).trans (wordGet v i))
    have z : mix u=mix v := List.ofFn_injective
      (congrArg (fun t => t.2.val) e)
    simpa only [mix,ite_eq_right h] using congrFun z i
  have card := Fintype.card_le_of_injective code' inj
  simp only [Bin,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Fintype.card_fin] at card
  have room : Nat.sqrt L+8≤L+1 := by
    have n := (growth b).1
    have p : 6 ≤ span x := by unfold span;omega
    change span x^2≤L+1-(Nat.sqrt L+8) at n
    have t : 0<span x^2 := by positivity
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2:ℕ)^(Nat.sqrt L+8))
  rw [←pow_add,show Nat.sqrt L+8+exponent y=L+1 from Nat.add_sub_of_le room]
  exact card.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) k))
end
end KnotRoundTrip.Next.Volume
