import FWSquareInfo

/-! Exact extra bits for an initial segment of the coordinatewise
    XOR of the two indices. The archive can be in any fixed order. -/
namespace FinalWeave.XorBits
open CoastlineQ.Own.Cube.OriginCut
open Pairs (Input)
open scoped Classical
noncomputable section

variable {E a b : ℕ}

def «prefix» (le : a≤E) (i j : Input E) : Input a :=
  fun k => i (Fin.castLE le k) ^^ j (Fin.castLE le k)

def tailCode (a : ℕ) (j : Input E) : Input (E-a) :=
  fun k => j ⟨a+k.val,by omega⟩

theorem reconstruct (le : a≤E) (i j z : Input E)
    (pre : XorBits.prefix le i j=XorBits.prefix le i z)
    (last : tailCode a j=tailCode a z) : j=z := by
  funext t
  by_cases h : t.val<a
  · let k : Fin a := ⟨t.val,h⟩
    have e : (i t ^^ j t)=(i t ^^ z t) := congrFun pre k
    exact (by decide : ∀ u v w : Bool, (u ^^ v)=(u ^^ w) → v=w) _ _ _ e
  let k : Fin (E-a) := ⟨t.val-a,by omega⟩
  have eq : (⟨a+k.val,by omega⟩ : Fin E)=t := Fin.ext (by dsimp [k];omega)
  have e := congrFun last k
  rw [tailCode,tailCode,eq] at e
  exact e

theorem cost (le : a≤E) (e : Fin ((2^E)^2) ≃ (Input E × Input E)) :
    SquareInfo.Recover (fun k => XorBits.prefix le (e k).1 (e k).2) b ↔
      2*E-a ≤ b := by
  constructor
  · intro can
    have h := SquareInfo.capacity can (Finset.card_le_univ _)
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
    rw [←pow_mul,←pow_add] at h
    have upper := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
    omega
  intro enough
  have size : Fintype.card (Input E × Input (E-a)) ≤ Fintype.card (Input b) := by
    simp only [Fintype.card_prod,Input,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le size
  let tag := fun k => encode ((e k).1,tailCode a (e k).2)
  let message := fun k => (XorBits.prefix le (e k).1 (e k).2,tag k)
  have inj : Function.Injective message := by
    intro i j eq
    have bit : XorBits.prefix le (e i).1 (e i).2 = XorBits.prefix le (e j).1 (e j).2 :=
      congrArg Prod.fst eq
    have keys : ((e i).1,tailCode a (e i).2)=((e j).1,tailCode a (e j).2) :=
      encode.injective (congrArg Prod.snd eq)
    have first : (e i).1=(e j).1 := (Prod.mk.inj keys).1
    rw [first] at bit
    exact e.injective (Prod.ext first (reconstruct le _ _ _ bit (congrArg Prod.snd keys)))
  let read := Function.extend message id
    (fun _ => (⟨0,by positivity⟩ : Fin ((2^E)^2)))
  exact ⟨tag,fun y w => read (y,w),fun k => inj.extend_apply _ _ k⟩

end
end FinalWeave.XorBits
#print axioms FinalWeave.XorBits.reconstruct
#print axioms FinalWeave.XorBits.cost
