import PickClock

/-! The complete time fibre has no hidden periodic identification.
Moving any unused bit from 1 to 0 decreases the time and does not
change the visible assignment. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

theorem binary_order (x y : Bits) (l : x.length=y.length)
    (m : ∀ i, Assignment.get x i=true → Assignment.get y i=true) :
    Nat.fromBits x≤Nat.fromBits y := by
  induction x generalizing y with
  | nil => exact Nat.zero_le _
  | cons b x ih =>
    cases y with
    | nil => simp at l
    | cons d y =>
      have v := m 0
      have q : b=true → d=true := v
      have t : x.length=y.length := by simpa using l
      have w := ih y t (fun i => m (i+1))
      rw [Nat.fromBits,Nat.fromBits,t]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by cases b <;> cases d <;> simp_all)) w

theorem earlier (n : ℕ) (l : ∀ i, a i=true → b i=true) : instant n a≤ instant n b := by
  refine binary_order _ _ (by simp [timeWord]) ?_
  intro i
  by_cases h : i<arity n
  · simp only [timeWord,Assignment.ofFn_get _ h]
    exact l i
  simp [timeWord,Assignment.get,List.getElem?_eq_none
    (show (Assignment.ofFn (arity n) a).length≤ i by simpa using le_of_not_gt h)]

theorem leading (n : ℕ) (e : a 0=false) : instant n a≤deadline (desc n) := by
  have g : (timeWord n a).length=arity n := Assignment.ofFn_length _ _
  have h := room n
  have f : Assignment.get (timeWord n a) 0=false := (Assignment.ofFn_get a (by omega)).trans e
  rw [instant]
  cases k : timeWord n a with
  | nil => exact Nat.zero_le _
  | cons b x =>
    rw [k] at f g
    change b=false at f
    rw [List.length_cons] at g
    have l : x.length+1=arity n := g
    have r : x.length=2*N (desc n)+2 := by unfold arity wires at l;omega
    rw [f,Nat.fromBits,ite_eq_right (by decide : ¬false=true),zero_mul,zero_add]
    exact (Nat.fromBits_lt_pow_length x).le.trans_eq (by rw [r];rfl)

theorem forward (v : vertex φ a) : view false φ.encode.length (inject false φ.encode.length a)=a := by
  funext i
  by_cases h : i<φ.encode.length+1
  · simp [view,inject,h,Nat.le_of_lt_succ h]
  rw [view,ite_eq_right h]
  exact (v.1 i (le_of_not_gt h)).symm
theorem padding (n : ℕ) (a : TotalAssignment) (i : ℕ) (l : arity n≤ i) :
    inject false n a i=false := by
  have := room n
  rw [inject,ite_eq_right (by omega)]

theorem keep (e : shell φ.encode.length s) (h : φ.Is3CNF) (v : vertex φ a) :
    node φ.encode.length s (candidate φ.encode) (inject false φ.encode.length a) := by
  apply (exact_node e h _).mpr
  exact ⟨padding _ _,leading _ (by simp [inject]),by rw [forward v]; exact v⟩

theorem lower (e : shell φ.encode.length s) (h : φ.Is3CNF)
    (u : node φ.encode.length s (candidate φ.encode) b)
    (m : ∀ i, a i=true → b i=true)
    (g : ∀ i, 0 < i → i≤ φ.encode.length+1 → a i=b i) :
    node φ.encode.length s (candidate φ.encode) a := by
  have u := (exact_node e h _).mp u
  apply (exact_node e h _).mpr
  refine ⟨fun i p => ?_,(earlier _ m).trans u.2.1,?_⟩
  · by_contra! v
    have x : b i=true := m _ (by simpa using v)
    simp [u.1 i p] at x
  have t : view false φ.encode.length a=view false φ.encode.length b := by
    funext i;unfold view;split
    · exact g _ (by omega) (by omega)
    rfl
  rw [t];exact u.2.2

end
end KnotRoundTrip.Next.Shore.Pick
