import TSplice
import NWeight

/-! A physical tick crosses at most one of any set of distinct cuts.
There is no arbitrary memory limit on either side. The message alphabet
is the actual next control state plus one end marker. -/
namespace KnotRoundTrip.Next.Tape
open PNP.ClockBridge PNP.TriangleSimulation Finset
open scoped Classical
noncomputable section

variable {P : OneHead} {x : P.Config} {l : ℕ} {k j : ℤ}
def passes (P : OneHead) (x : P.Config) (k : ℤ) :=
  west k (P.next x).pos≠west k x.pos

theorem unique (a : passes P x k) (b : passes P x j) : k=j := by
  have h := move_bound P x
  simp [passes,west] at a b
  by_cases h₁ : x.pos ≤ k <;> by_cases h₂ : x.pos ≤ j <;>
    by_cases h₃ : (P.next x).pos ≤ k <;> by_cases h₄ : (P.next x).pos ≤ j <;>
    simp_all <;> omega

theorem once (P : OneHead) (x : P.Config) (cuts : Fin l → ℤ)
    (distinct : Function.Injective cuts) :
    (∑ i, if passes P x (cuts i) then 1 else 0 : ℕ)≤1 := by
  by_cases h : ∃ i, passes P x (cuts i)
  · obtain ⟨i,t⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left t]
    intro j _ n
    exact ite_eq_right (fun u => n (distinct (unique u t)))
  have no (i) : ¬passes P x (cuts i) := fun u => h ⟨i,u⟩
  simp [no]

theorem pay (P : OneHead) (x : P.Config) (cuts : Fin l → ℤ)
    (distinct : Function.Injective cuts) (r : ℕ) :
    (∑ i, (trail P (cuts i) r x).length)≤r := by
  induction r generalizing x with
  | zero => simp [trail]
  | succ r ih =>
    have e (i) : (trail P (cuts i) (r+1) x).length =
        (trail P (cuts i) r (P.next x)).length + if passes P x (cuts i) then 1 else 0 := by
      rw [trail,passes]
      split <;> simp_all
    simp_rw [e]
    rw [sum_add_distrib]
    exact Nat.add_le_add (ih _) (once P x cuts distinct)

theorem at_least (P : OneHead) (x : P.Config) (cuts : Fin l → ℤ)
    (distinct : Function.Injective cuts) (r d : ℕ)
    (h : ∀ i, d<(trail P (cuts i) r x).length) :
    l*(d+1)≤r := by
  apply le_trans _ (pay P x cuts distinct r)
  have v := sum_le_sum (s:=univ) (f:=fun _ => d+1)
    (g:=fun i => (trail P (cuts i) r x).length) (fun i _ => h i)
  simpa using v

def code (P : OneHead) (d : ℕ) (u : List (Fin P.states)) :=
  fun i : Fin d => u[i.val]?
theorem separate (P : OneHead) {u v : List (Fin P.states)} {d : ℕ}
    (a : u.length≤d) (b : v.length≤d) (e : code P d u=code P d v) : u=v := by
  apply List.ext_getElem?
  intro i
  by_cases small : i<d
  · exact congrFun e ⟨i,small⟩
  rw [List.getElem?_eq_none (by omega : u.length ≤ i),List.getElem?_eq_none (by omega : v.length ≤ i)]

theorem consistent {c : P.Config} {s t : ℕ} {u v : Bool}
    (hs : P.result (orbit P.next s c).control=some u)
    (ht : P.result (orbit P.next t c).control=some v) : u=v := by
  have atS := orbit_stays P.next c s (s+t) (by omega) (P.stopped _ hs)
  have atT := orbit_stays P.next c t (s+t) (by omega) (P.stopped _ ht)
  rw [← atS,atT,ht] at hs
  exact (Option.some.inj hs).symm

end
end KnotRoundTrip.Next.Tape
