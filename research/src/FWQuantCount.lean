import FWQuantDirection

/-! Count all even masks that change one of two nested cut parities.
    A coordinate in each of the three regions gives a section of the
    joint three-bit map. Translation then identifies all eight fibres. -/
namespace FinalWeave.QuantCount
open PNP.Replay (Slot)
open Paid (Vec)
open Mask (F mass)
open StopParity (part)
open QuantIsolate (bad)
open scoped Classical
noncomputable section

variable {E : ℕ} {S U : Finset (Slot E)} {i j k : Slot E}

def directions (S U : Finset (Slot E)) : Finset (Vec E) :=
  Finset.univ.filter (fun v => bad S U v)

@[simp] theorem mem {v : Vec E} : v∈directions S U ↔ bad S U v := by
  simp [directions]

abbrev Triple := F × F × F

def observe (S U : Finset (Slot E)) : Vec E →+ Triple where
  toFun x := (part S x,part U x,mass x)
  map_zero' := by simp [part,mass]
  map_add' x y := by
    simp [part,mass,Finset.sum_add_distrib,Prod.mk_add_mk]

private def pulse (i : Slot E) (a : F) : Vec E := fun r => if i=r then a else 0

theorem onto (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uk : k∉U) :
    Function.Surjective (observe S U) := by
  rintro ⟨a,b,c⟩
  have ui := inside si
  have sk : k∉S := fun h => uk (inside h)
  refine ⟨pulse i a + pulse j (b-a) + pulse k (c-b),?_⟩
  simp [observe,part,mass,pulse,Finset.sum_add_distrib,si,sj,sk,ui,uj,uk]

def fibre (g : Vec E →+ Triple) (x : Triple) : Finset (Vec E) :=
  Finset.univ.filter (fun v => g v=x)

theorem same (g : Vec E →+ Triple) (surj : Function.Surjective g) (x y : Triple) :
    (fibre g x).card=(fibre g y).card := by
  have le (u v : Triple) : (fibre g u).card≤(fibre g v).card := by
    obtain ⟨t,ht⟩ := surj (v-u)
    apply Finset.card_le_card_of_injOn (fun z => t+z)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [map_add,ht,(Finset.mem_filter.mp hz).2,sub_add_cancel]⟩
    intro a _ b _ eq
    exact add_left_cancel eq
  exact le_antisymm (le x y) (le y x)

theorem blocks (g : Vec E →+ Triple) (surj : Function.Surjective g) (T : Finset Triple) :
    (Finset.univ.filter (fun v => g v ∈ T)).card=T.card*(fibre g 0).card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ T (fun v => g v)]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => same g surj x 0) ?_
  rw [Finset.sum_const,smul_eq_mul]

theorem each (g : Vec E →+ Triple) (surj : Function.Surjective g) (wide : 2≤E) :
    (fibre g 0).card=2^(2^E-3) := by
  have total := blocks g surj Finset.univ
  simp [Vec,Slot,Triple,F,Fintype.card_prod,ZMod.card] at total
  have enough : 4≤(2:ℕ)^E := Nat.pow_le_pow_right (by decide : 0<2) wide
  have num : (2:ℕ)^(2^E) = 2^3 * 2^(2^E-3) := by
    rw [←pow_add,Nat.add_sub_of_le (by omega : 3 ≤ 2^E)]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:ℕ)^3)
  exact total.symm.trans num

theorem count (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uk : k∉U)
    (wide : 2≤E) : (directions S U).card = 3*2^(2^E-3) := by
  let T := Finset.univ.filter (fun a : Triple => a.2.2=0 ∧ (a.1≠0 ∨ a.2.1≠0))
  have card : T.card=3 := by decide
  have eq : directions S U = Finset.univ.filter (fun v => observe S U v ∈ T) := by
    ext v
    simp only [mem,T,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have surj := onto inside si sj uj uk
  rw [eq,blocks _ surj,card,each _ surj wide]

end
end FinalWeave.QuantCount
#print axioms FinalWeave.QuantCount.onto
#print axioms FinalWeave.QuantCount.each
#print axioms FinalWeave.QuantCount.count
