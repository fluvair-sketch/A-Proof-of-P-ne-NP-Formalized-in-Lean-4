import UTrefoil
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Extraction from a *single*, unlabelled count. No colour assignment
is supplied to the counting operation. For m intended active and t
intended passive strands, the selected digit is (t+1)m. -/
namespace KnotRoundTrip.Next.Universal.Digits
open scoped Classical
open Finset
open Palette (Shade)
noncomputable section
variable {A : Type} {B m t k : ℕ}

def digit (v B k : ℕ) := (v/B^k)%B

theorem lower (s : Finset A) (r : A → ℕ) (room : s.card<B) (k : ℕ) :
    (∑ a∈s, if r a<k then B^(r a) else 0)<B^k := by
  have p : 0<B := lt_of_le_of_lt (Nat.zero_le _) room
  cases k with
  | zero => simp
  | succ l =>
    apply lt_of_le_of_lt (b:=(∑ _a∈s, B^l))
    · apply sum_le_sum
      intro a _
      split
      · next h => exact Nat.pow_le_pow_right p (by omega)
      · exact Nat.zero_le _
    rw [sum_const,smul_eq_mul,pow_succ',Nat.mul_lt_mul_right (by positivity)]
    exact room

theorem extract (s : Finset A) (r : A → ℕ) (room : s.card<B) (k : ℕ) :
    digit (∑ a∈s, B^(r a)) B k=(s.filter fun a => r a=k).card := by
  have p : 0<B := lt_of_le_of_lt (Nat.zero_le _) room
  let low := ∑ a∈s, if r a<k then B^(r a) else 0
  let count := (s.filter fun a => r a=k).card
  let high := ∑ a∈s, if k<r a then B^(r a-(k+1)) else 0
  have decomp : (∑ a∈s, B^(r a))=low+B^k*(count+B*high) := by
    unfold low count high
    rw [card_filter,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rcases lt_trichotomy (r a) k with small|eq|big
    · simp [small,small.ne,not_lt_of_gt small]
    · simp [eq]
    · simp only [not_lt_of_gt big,ite_false,big.ne.symm,big,ite_true,zero_add]
      rw [←mul_assoc,←pow_succ,←pow_add,Nat.add_sub_of_le big]
  have l : low<B^k := lower s r room k
  have c : count<B := lt_of_le_of_lt (card_filter_le _ _) room
  rw [digit,decomp,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c]

abbrev Top (m t : ℕ) := (Fin m ⊕ Fin t) → Shade
def active : Shade → Prop
  | .inl _ => True | .inr _ => False
def left (x : Top m t) := (univ.filter fun i => active (x (.inl i))).card
def right (x : Top m t) := (univ.filter fun i => active (x (.inr i))).card
def slot (x : Top m t) := (t+1)*left x+right x
def desired (x : Top m t) := (∀ i, active (x (.inl i))) ∧ (∀ j, ¬ active (x (.inr j)))
def base (m t : ℕ) := 9^(4*(m+t))
def total (s : Finset (Top m t)) := ∑ x∈s, base m t^(slot x)

theorem which (x : Top m t) : slot x=(t+1)*m ↔ desired x := by
  have a : left x=m ↔ ∀ i, active (x (.inl i)) := by
    unfold left
    conv_lhs => rhs;rw [← Fintype.card_fin m,← card_univ]
    rw [card_filter_eq_iff]
    simp
  have b : right x=0 ↔ ∀ j, ¬ active (x (.inr j)) := by
    simp [right,Finset.filter_eq_empty_iff]
  have le : right x≤t := (card_filter_le _ _).trans_eq (by simp)
  have eq : slot x=(t+1)*m ↔ left x=m ∧ right x=0 := by
    constructor
    · intro h
      have u := congrArg (fun n => n%(t+1)) h
      change ((t+1)*left x+right x)%(t+1)=((t+1)*m)%(t+1) at u
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega),Nat.mul_mod_right] at u
      rw [slot,u,add_zero] at h
      exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) h,u⟩
    · rintro ⟨e,u⟩
      rw [slot,e,u,add_zero]
  rw [eq,desired,a,b]

theorem room (s : Finset (Top m t)) (pos : 0<m+t) : s.card<base m t := by
  have bound : Fintype.card (Top m t)=735^(m+t) := by
    rw [Fintype.card_fun,Palette.order,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  apply lt_of_le_of_lt (card_le_univ s)
  rw [bound,base,pow_mul]
  exact Nat.pow_lt_pow_left (by decide) pos.ne'

theorem total_digit (s : Finset (Top m t)) (pos : 0<m+t) :
    digit (total s) (base m t) ((t+1)*m)=(s.filter desired).card := by
  rw [total,extract _ _ (room s pos)]
  simp_rw [which]
end
end KnotRoundTrip.Next.Universal.Digits
