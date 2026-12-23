import HistoryCode

/-!
First choose any machines. On the same public input, at all the
specified cuts, even the variable-length descriptions remaining after
all forced control symbols are removed must be long. -/
namespace Elevator.History
open Complexity Finset KnotRoundTrip.Next Wall
open scoped Classical
noncomputable section
variable {k : ℕ} (D : Tester)

def binary (i : Fin (Inside.cuts k)) (u : Inside.Data k) : Word :=
  (Horizontal.reduced (history (D.P k) (D.time k) i) u).flatMap (word D.tm (D.S (N k)))

theorem free (i : Fin (Inside.cuts k)) : Inside.Coding.independent (binary D i) :=
  fun u v h => Horizontal.irreducible _ (sep (D.sound k) i) u v
    (reflect (M:=D.tm) (S:=D.S (N k)) h)

def Long (u : Inside.Data k) := ∀ i, k^3/2 < (binary D i u).length

theorem few (k r : ℕ) :
    ∃ bad : Finset (Inside.Data k), bad.card≤Inside.cuts k*2^r ∧
      ∀ u∉bad, ∀ i, r < (binary D i u).length := by
  let short (i : Fin (Inside.cuts k)) := univ.filter fun u => (binary D i u).length≤r
  have cap (i) : (short i).card≤2^r := by
    let U := short i
    let f : ↥U → Word := fun u => binary D i u.val
    have sep' : Inside.Coding.independent f := fun a b p => Subtype.ext (free D i a.val b.val p)
    have len (u : ↥U) : (f u).length≤r := (mem_filter.mp u.property).2
    have z := Inside.Coding.clean_kraft f sep' r len
    have w := sum_le_sum (s:=univ) (f:=fun _ : ↥U => (1:ℕ))
      (g:=fun u => 2^(r-(f u).length)) (fun _ _ => Nat.two_pow_pos _)
    simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_coe,U] using w.trans z
  refine ⟨univ.biUnion short,?_,fun u away i => ?_⟩
  · apply card_biUnion_le.trans
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => cap i)
  · exact lt_of_not_ge fun hit => away
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)

theorem family {A : Type} [Fintype A] (F : A → Tester)
    (big : 6≤k) (fits : Fintype.card A ≤ 2^(k^3/4)) :
    ∃ u : Inside.Data k, ∀ a, Long (F a) u := by
  choose bad count all using fun a => few (F a) k (k^3/2)
  have enough : (univ.biUnion bad).card < (univ : Finset (Inside.Data k)).card := by
    rw [card_univ,Inside.population]
    have total := sum_le_sum (s:=univ) (fun i _ => count i)
    rw [sum_const,card_univ,smul_eq_mul] at total
    exact lt_of_le_of_lt (card_biUnion_le.trans (total.trans (Nat.mul_le_mul_right _ fits))) (Wall.room big)
  obtain ⟨u,_,ok⟩ := exists_mem_notMem_of_card_lt_card enough
  exact ⟨u,fun a => all a u fun hit => ok (mem_biUnion.mpr ⟨a,mem_univ _,hit⟩)⟩

theorem simultaneous (F : ℕ → Tester) :
    ∃ x : ∀ k, Inside.Data k, ∀ k : ℕ, 6≤k → ∀ a < 2^(k^3/4), Long (F a) (x k) := by
  have each (k : ℕ) : ∃ u : Inside.Data k, 6≤k → ∀ a < 2^(k^3/4), Long (F a) u := by
    by_cases big : 6≤k
    · obtain ⟨u,h⟩ := family (fun i : Fin (2^(k^3/4)) => F i.val) big (Fintype.card_fin _).le
      exact ⟨u,fun _ a ha => h ⟨a,ha⟩⟩
    · exact ⟨fun _ => false,fun h => (big h).elim⟩
  exact Classical.axiomOfChoice each

theorem many {u : Inside.Data k} (long : Long D u) (pos : 0<k) :
    32*k^7 < ∑ i, (binary D i u).length := by
  have a : Inside.cuts k*(k^3/2+1) ≤ ∑ i, (binary D i u).length := by
    have q := sum_le_sum (s:=univ) (f:=fun _ : Fin (Inside.cuts k) => k^3/2+1)
      (g:=fun i => (binary D i u).length) (fun i _ => show k^3/2+1≤(binary D i u).length from long i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
    exact q
  have b := Nat.mul_lt_mul_of_pos_left (show k^3 < 2*(k^3/2+1) by omega)
    (show 0<32*k^4 from Nat.mul_pos (by decide) (Nat.pow_pos pos))
  rw [show 32*k^4*k^3=32*k^7 by ring,←Nat.mul_assoc,show 32*k^4*2=Inside.cuts k by
    unfold Inside.cuts;ring] at b
  exact b.trans_le a

end
end Elevator.History
#print axioms Elevator.History.free
#print axioms Elevator.History.simultaneous
#print axioms Elevator.History.many
