import MPrefix
import Mathlib.Tactic.Choose

set_option maxHeartbeats 60000

/-!
A maximal counting inequality at every stopping prefix simultaneously.
For a binary transcript f, let V(p) be the number of inputs still
possible given p. At most H inputs ever reach a prefix with
V(p) * 2^|p| ≤ H, even if the time of inspection depends on the input.
No union over time and no prior running-time cap are used.
-/
namespace Elevator.Volume
open Finset KnotRoundTrip.Next
abbrev Digits := List (Fin 2)
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {m : ℕ}

def survivors (f : A → List (Fin m)) (p : List (Fin m)) := univ.filter fun a => p <+: f a
theorem inside (f : A → List (Fin m)) (p : List (Fin m)) (u : A) :
    u∈survivors f p ↔ p <+: f u := by simp [survivors]

variable (f : A → Digits) (H : ℕ)
def cheap (p : Digits) := (survivors f p).card * 2^p.length ≤ H
def ever (a : A) := ∃ p, p <+: f a ∧ cheap f H p
def rare := univ.filter (ever f H)
def minimal (p : Digits) := cheap f H p ∧ ∀ q, q <+: p → cheap f H q → p.length≤q.length

theorem first (a : A) (e : ever f H a) : ∃ p, p <+: f a ∧ minimal f H p := by
  have seen : ∃ n, ∃ p, p <+: f a ∧ cheap f H p ∧ p.length=n := by
    obtain ⟨p,h,z⟩ := e
    exact ⟨_,p,h,z,rfl⟩
  obtain ⟨p,t,z,r⟩ := Nat.find_spec seen
  exact ⟨p,t,z,fun q l h => r.trans_le (Nat.find_min' seen ⟨q,l.trans t,h,rfl⟩)⟩

theorem antichain {p q : Digits} (a : minimal f H p) (b : minimal f H q) (sub : p <+: q) :
    p=q := by
  obtain ⟨u,rfl⟩ := sub
  have d := b.2 p (List.prefix_append _ _) a.1
  rw [List.length_append] at d
  have zero : u=[] := List.length_eq_zero_iff.mp (by omega)
  rw [zero,List.append_nil]

theorem packing (F : Finset Digits) (ok : ∀ p∈F, minimal f H p) :
    ∑ p∈F, (survivors f p).card ≤ H := by
  let d := ∑ p ∈ F, p.length
  let g := fun a : ↥F => a.val
  have clean : Inside.Coding.independent g :=
    fun a b e => Subtype.ext (antichain f H (ok _ a.property) (ok _ b.property) e)
  have len (a : ↥F) : (g a).length ≤ d :=
    single_le_sum (f:=List.length) (fun _ _ => Nat.zero_le _) a.property
  have k := Inside.Coding.clean_kraft g clean d len
  have point (a : ↥F) :
      (survivors f (g a)).card * 2^d ≤ H * 2^(d-(g a).length) := by
    have e := Nat.mul_le_mul_right (2^(d-(g a).length)) (ok a.val a.property).1
    rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (len a)] at e
    exact e
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  rw [← Finset.sum_attach F (fun p => (survivors f p).card),Finset.attach_eq_univ,
    Finset.sum_mul]
  have right := Nat.mul_le_mul_left H k
  rw [Finset.mul_sum] at right
  exact (sum_le_sum (s:=univ) (fun a _ => point a)).trans right

theorem maximal : (rare f H).card≤H := by
  choose hit cond using fun a : ↥(rare f H) => first f H a.val (mem_filter.mp a.property).2
  let F := univ.image hit
  have good (p) (hp : p∈F) : minimal f H p := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact (cond a).2
  have cover : rare f H ⊆ F.biUnion (survivors f) := by
    intro a ha
    let b : ↥(rare f H) := ⟨a,ha⟩
    exact mem_biUnion.mpr ⟨hit b,mem_image.mpr ⟨b,mem_univ _,rfl⟩,
      (inside _ _ _).mpr (cond b).1⟩
  exact (card_le_card cover).trans (card_biUnion_le.trans (packing f H F good))

theorem uniform {a : A} (notRare : a∉rare f H) {p : Digits} (q : p <+: f a) :
    H < (survivors f p).card * 2^p.length :=
  lt_of_not_ge fun h => notRare (mem_filter.mpr ⟨mem_univ _,p,q,h⟩)

end
end Elevator.Volume
#print axioms Elevator.Volume.maximal
#print axioms Elevator.Volume.uniform
