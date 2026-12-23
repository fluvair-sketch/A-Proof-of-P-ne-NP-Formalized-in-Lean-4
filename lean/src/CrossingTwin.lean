import CrossingAscent
import CrossingLast

/-! A fixed machine that quickly writes ZERO supplies positive rival cylinders at every large length. If such a page were negative, the tiny run would be correct there and would violate the native lower bound. No global correctness is assumed for this rival machine. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
set_option maxHeartbeats 650000 in
theorem quick_yes (alive : M.qstart≠M.qhalt) {b : ℕ}
    (quick : ∀ x : Bits, Bypass.instant M x b) :
    ∃ N, ∀ n≥N, Cylinder.overhead M≤n ∧
      ∀ x∈Cylinder.block M n, x.length=n ∧ x∈Shore.Q := by
  obtain ⟨K,N,H,_,r⟩ := Plain.pages M alive
  obtain ⟨J,f⟩ := Cylinder.each M H
  refine ⟨J+N+K*b+1,fun n l => ?_⟩
  obtain ⟨k,h⟩ := f n (by omega)
  refine ⟨k,fun x p => ?_⟩
  have len := (Coast.Native.words_iff ..).mp ((Cylinder.fraction M n k).1 p)
  refine ⟨len,?_⟩
  by_contra no
  obtain ⟨a,t,v⟩ := h x p
  have s := r a t (by rw [v,len];omega)
  rw [v,len] at s
  obtain ⟨c,e,stop,out⟩ := quick x
  have ok : Cylinder.correct M x c :=
    iff_of_false no (fun e => (by decide : Γ.zero≠Γ.one) (out.symm.trans e))
  have big := s _ _ e stop ok
  have y : 1≤Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have high : n≤Size.width n := Nat.le_mul_of_pos_right _ y
  omega

def witnessMachine (M : TM j) := Bypass.wrap M 1 (fun _ _ => true)
theorem positive (M : TM j) :
    ∃ N, ∀ n≥N, Cylinder.overhead (witnessMachine M)≤n ∧
      ∀ x∈Cylinder.block (witnessMachine M) n, x.length=n ∧ x∈Shore.Q := by
  apply quick_yes (b:=4)
  · change (Sum.inl (.inl (0,true)) : Bypass.State M 1)≠Sum.inr M.qhalt
    intro e;cases e
  intro x
  exact Bypass.skip M 1 _ x (by decide) rfl

theorem many_yes (S : ℕ → Finset Bits) (L : Language) (k : ℕ)
    (size : ∀ n, k≤n → S n⊆Coast.Native.words n ∧ (S n).card=2^(n-k) ∧
      (S n).card*2^k=(Coast.Native.words n).card)
    (u : ∃ N, ∀ n≥N, k≤n ∧ ∀ x∈S n, x.length=n ∧ x∈L) :
    ∃ N, ∀ n≥N, ∃ x∈L, x.length=n := by
  obtain ⟨N,f⟩ := u
  refine ⟨N,fun n l => ?_⟩
  obtain ⟨s,h⟩ := f n l
  have v : (S n).Nonempty := Finset.card_pos.mp
    ((Nat.two_pow_pos _).trans_eq (size _ s).2.1.symm)
  obtain ⟨y,g⟩ := v
  exact ⟨y,(h y g).2,(h y g).1⟩

theorem abundant (M : TM j) : ∃ N, ∀ n≥N, fertile n :=
  many_yes (Cylinder.block (witnessMachine M)) Shore.Q (Cylinder.overhead (witnessMachine M))
    (Cylinder.fraction _) (positive M)

theorem every_length (d : M.DecidesInTime Shore.Q T) (w : BigO T (·^a)) :
    ∃ B N, (∀ x : Bits, header M <+: x → samePast M (header M) x B ∧
        arrival M x ((header M).length+1) B) ∧
      ∀ n≥N, ∃ t<B, turning M n t := by
  obtain ⟨B,N,v,g⟩ := shared_cut d w
  obtain ⟨K,h⟩ := abundant M
  exact ⟨B,max N K,v,fun n l => g n (max_le_iff.mp l).1 (h n (max_le_iff.mp l).2)⟩

end
end KnotRoundTrip.Next.Crossing
