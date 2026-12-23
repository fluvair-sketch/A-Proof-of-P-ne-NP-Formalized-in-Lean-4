import LiftEcho
import LiftLast

/-! Order of quantifiers in the dynamic public history.
A finite plan of prescribed suffix lengths (one per possible
rightmost difference) identifies the full word at level two.
This recovers public input, not the value of a SAT predicate. -/
namespace Elevator.Echo
open Complexity LivePairs LiveFork FixedTests PNP.TriangleSimulation
open scoped Classical
noncomputable section

def value (x : W) : Bool := decide (sensor.answer x=1)
theorem binary (x : W) : sensor.answer x<2 :=
  (apex op (radius 1 x) (start x)).isLt

theorem timetable (N : ℕ) :
    ∃ n : Fin N → ℕ, (∀ i, n i<2*N+2) ∧
      ∀ t : Fin N → W, (∀ i, (t i).length=n i) →
      ∀ x y : W, x.length=N → y.length=N →
        ((∀ i, value (x++t i)=value (y++t i)) ↔ x=y) := by
  have clocks (i : Fin N) : ∃ n k : ℕ, n<2*N+2 ∧ N+n+2+(i.val+1)=2^k :=
    align (i:=i.val+1) (by omega) (by omega)
  choose n k bound e using clocks
  refine ⟨n,bound,fun t ht x y hx hy => ⟨?_,fun eq => by rw [eq];simp⟩⟩
  intro same
  by_contra ne
  obtain ⟨j,lt,diff,tail⟩ := latest (hx.trans hy.symm) ne
  let i : Fin N := ⟨j,by omega⟩
  have a := detects (hx.trans hy.symm) lt diff tail (t i) (k i)
    (by rw [hx,ht];exact e i)
  have b := decide_eq_decide.mp (same i)
  have u := binary (x++t i)
  have v := binary (y++t i)
  omega

/-- Even arbitrary processing cannot encode every N-bit public
word injectively into fewer than N Boolean replies. -/
theorem lower {N B : ℕ} (f : (Fin N → Bool) → (Fin B → Bool)) (e : Function.Injective f) :
    N≤B := by
  have h := Fintype.card_le_of_injective f e
  have p : 2^N ≤ 2^B := by simpa [Fintype.card_fun] using h
  by_contra! l
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) l)) p

theorem identity {q r : Query} {k h : ℕ}
    (level : 2≤k) (len : (packed q).length=(packed r).length)
    (long : 2*(packed q).length ≤ h) (prior : Elevator.Context.past k h q r) : q=r := by
  have eq : packed q=packed r := by
    by_contra ne
    obtain ⟨n,le,hit⟩ := Echo.exact len ne
    obtain ⟨pick,e⟩ := signature_component (show sensor∈inventory 2 from mem_inventory.mpr (by decide))
    have clash (t : W) (ht : t.length=n)
        (same : signature 2 (packed q++t)=signature 2 (packed r++t)) : False :=
      hit t ht ((e _).symm.trans ((congrArg pick same).trans (e _)))
    by_cases short : n≤h
    · have a := prior (zeros n) (by rw [zeros,List.length_replicate];exact short)
      apply clash (zeros n) List.length_replicate
      rw [← Elevator.Context.plus_word,← Elevator.Context.plus_word]
      exact LivePairs.lower level (congrArg Prod.fst a)
    · have a := prior (zeros h) (by rw [zeros,List.length_replicate])
      apply clash (zeros h++[false])
        (by simp only [zeros,List.length_append,List.length_replicate,List.length_cons,List.length_nil];omega)
      rw [← Elevator.Context.child_word,← Elevator.Context.child_word]
      exact LivePairs.lower level (congrFun (congrArg Prod.snd a) false)
  exact Prod.ext (by simpa only [packed,pairFst_pair] using congrArg pairFst eq)
    (by simpa only [packed,pairSnd_pair] using congrArg pairSnd eq)

theorem limit {k h N : ℕ} {φ : SAT.CNF} {p : World → W}
    (level : 2≤k) (a : Ticket.Four k h N φ p) :
    h < 2*(packed (Ticket.entry φ p Ticket.base)).length := by
  have here : Ticket.base∈Ticket.group := Finset.mem_insert_self _ _
  have next : turn Ticket.base∈Ticket.group := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  by_contra! large
  have len := (EqualReturn.lengths (a.shape _ here _ next)).2.2.1
  have same := identity level len large (a.past _ here _ next)
  have eq := (Ticket.carry a).1 here next (congrArg Prod.snd same)
  exact (by decide : Ticket.base≠turn Ticket.base) eq

theorem distinct_orders :
    (∀ h N : ℕ, Ticket.FourAt 2 h N) ∧
    ¬∃ φ p, ∀ h : ℕ, Ticket.Four 2 h 0 φ p := by
  constructor
  · intro h N
    obtain ⟨φ,p,a,_⟩ := Sample.unbounded h N
    exact ⟨φ,p,a⟩
  · rintro ⟨φ,p,h⟩
    let n := 2*(packed (Ticket.entry φ p Ticket.base)).length
    exact (lt_irrefl n) (limit le_rfl (h n))

end
end Elevator.Echo
#print axioms Elevator.Echo.timetable
#print axioms Elevator.Echo.lower
#print axioms Elevator.Echo.identity
#print axioms Elevator.Echo.limit
#print axioms Elevator.Echo.distinct_orders
