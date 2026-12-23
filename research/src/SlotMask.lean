import SlotPrice
import LapClosure

/-! For the gate admitting all candidates there is a canonical
matching of return cycles with genuine positive probe answers.
Exchange the fallback and the maximum. They coincide on a negative
input. No claim that the mathematical renaming is in FP. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Register (Gate)
open Thread (candidate best Built)
open Shores (span repeated)
open Reverse (firstSet lastSet slots)
open BarrierRoundTrip.Positive.Lap (probe above losses mask solved in_losses miss)
variable {x y h : W} {f : W → W}

def fullGate : Gate := fun _ _ => true
def root (x : W) := repeated x false
theorem all_sound (x z : W) : Plain.sound x z (fullGate x) :=
  fun _ _ p => (Bool.false_ne_true p.symm).elim
theorem all_selected (x a : W) : a∈firstSet fullGate x ↔ candidate x a :=
  Reverse.first_mem.trans ⟨And.right,fun t => ⟨rfl,t⟩⟩
theorem all_returned {h x : W} (t : best x h) (a : W) :
    a∈lastSet fullGate x ↔ candidate x a ∧ a≠h := by
  have e : best x a ↔ a=h := ⟨fun u => (Thread.max_unique _).unique u t,fun q => q.symm ▸ t⟩
  rw [Reverse.last_mem,Reverse.active,←Reverse.first_mem,all_selected,e]

theorem witness (x a : W) :
    Positive.witness x (probe x) a ↔ candidate x a ∧ a≠root x := by
  refine ⟨fun q => ⟨q.2.1,fun e => (above x).not_ge (q.2.2.trans_eq e)⟩,?_⟩
  rintro ⟨p,k⟩
  have u := p.2.resolve_left k
  exact ⟨Positive.Lap.width x,p,(Thread.preferred rfl u.1
    (by rw [Positive.Lap.width,span];omega)).le⟩

def exchange (x h : W) := Equiv.swap (root x) h

theorem exchange_ok (q : best x h) (a : W) :
    candidate x (exchange x h a) ↔ candidate x a := by
  have v := Thread.fallback x
  by_cases u : a=root x
  · rw [u,exchange,Equiv.swap_apply_left];exact iff_of_true q.1 v
  by_cases k : a=h
  · rw [k,exchange,Equiv.swap_apply_right];exact iff_of_true v q.1
  rw [exchange,Equiv.swap_apply_of_ne_of_ne u k]

theorem activity (q : best x h) (n : x∉solved f) (a : W) :
    exchange x h a∈losses f x ↔ a∈lastSet fullGate x := by
  have z : exchange x h h=root x := Equiv.swap_apply_right _ _
  rw [in_losses,miss,and_iff_left n,witness,exchange_ok q,all_returned q]
  have e : exchange x h a=root x ↔ a=h :=
    ⟨fun t => (exchange x h).injective (t.trans z.symm),fun t => t.symm ▸ z⟩
  exact and_congr_right (fun _ => not_congr e)

theorem moved (q : best x h) (n : x∉solved f) :
    (lastSet fullGate x).image (exchange x h)=losses f x := by
  ext b
  obtain ⟨a,rfl⟩ := (exchange x h).surjective b
  rw [activity q n,mem_image]
  exact ⟨fun ⟨b,p,t⟩ => (exchange x h).injective t ▸ p,fun t => ⟨_,t,rfl⟩⟩
theorem active_count (x : W) (f : W → W) :
    (losses f x).card=if x∈solved f then 0 else (lastSet fullGate x).card := by
  by_cases z : x∈solved f
  · have zero : losses f x=∅ := by ext a;simp [in_losses,miss,z]
    rw [zero,card_empty,ite_eq_left z]
  obtain ⟨a,h,_⟩ := Thread.max_unique x
  rw [ite_eq_right z,←moved h z,card_image_of_injective _ (exchange x a).injective]

end
end KnotRoundTrip.Next.SlotSpace
