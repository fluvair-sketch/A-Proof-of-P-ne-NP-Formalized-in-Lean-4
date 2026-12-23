import Mathlib.Tactic.Ring

/-!
Two-strand *braid* calculation in exponent coordinates. In the Artin
presentation B₂ has one generator and no relations. Geometric realization,
ambient isotopy and the names of the closures are NOT encoded here.
-/
namespace KnotRoundTrip.B2

abbrev Diagram := List Bool   -- true is the chosen positive crossing
def step (b : Bool) : ℤ := if b then 1 else -1
def exp : Diagram → ℤ
  | [] => 0
  | b :: w => step b + exp w
def same (e : ℤ) := e % 2 = 0
def swap (e : ℤ) := e % 2 = 1
def links (e k : ℤ) := e = 2*k
def lifts (p : Bool) (e : ℤ) := e % 2 = if p then 1 else 0

theorem stack (v w : Diagram) : exp (v ++ w) = exp v + exp w := by
  induction v with
  | nil => simp [exp]
  | cons b v ih => simp [exp,ih,add_assoc]

theorem cancellation (v w : Diagram) (b : Bool) :
    exp (v ++ b :: (!b) :: w) = exp (v ++ w) := by
  rw [stack,stack,exp,exp]
  cases b <;> simp [step]

theorem endpoint (w : Diagram) : exp w % 2 = (w.length : ℤ) % 2 := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [exp,List.length_cons]; cases b <;> simp only [step] <;> omega

theorem lifts_compose {a b : Bool} {e f : ℤ} (h : lifts a e) (k : lifts b f) :
    lifts (a ^^ b) (e+f) := by
  cases a <;> cases b <;> simp [lifts] at * <;> omega

theorem fibre (p : Bool) (e : ℤ) :
    lifts p e ↔ ∃ k : ℤ, e = (if p then 1 else 0) + 2*k := by
  cases p <;> simp only [lifts,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    constructor
    · intro h; exact ⟨e/2,by omega⟩
    · rintro ⟨k,h⟩; omega

/-- Even naming each of two transpositions does not restrict the
linking number of their composite unless the choices are tied. -/
theorem free_link (p : Bool) (k : ℤ) :
    ∃ e f : ℤ, lifts p e ∧ lifts p f ∧ links (e+f) k := by
  cases p
  · exact ⟨0,2*k,rfl,by simp [lifts],by simp [links]⟩
  · exact ⟨1,2*k-1,rfl,by simp only [lifts,ite_true]; omega,by unfold links; omega⟩

theorem same_lift {e : ℤ} (h : lifts true e) :
    same (e+e) ∧ links (e+e) e ∧ e%2=1 ∧ e≠0 ∧ e+e≠0 := by
  simp only [lifts,ite_true] at h
  unfold same links
  omega

theorem inverse_lift {e : ℤ} {p : Bool} (h : lifts p e) :
    lifts p (-e) ∧ links (e + -e) 0 := by
  cases p <;> simp [lifts,links] at * <;> omega

/-- A normalized section of B₂ → S₂ has an odd factor-set value at
(swap,swap) in the kernel measured in full turns. -/
theorem extension (s : Bool → ℤ) (unit : s false=0) (h : ∀ p, lifts p (s p)) :
    ∃ k : ℤ, k%2=1 ∧ s true+s true-s (true ^^ true)=2*k := by
  refine ⟨s true,(same_lift (h _)).2.2.1,?_⟩
  rw [Bool.xor_self,unit];omega

theorem no_section :
    ¬∃ s : Bool → ℤ, (∀ p, lifts p (s p)) ∧ (∀ a b, s (a ^^ b)=s a+s b) := by
  rintro ⟨s,h,prod⟩
  have z := prod false false
  have w := prod true true
  change s false=s false+s false at z
  change s false=s true+s true at w
  have ne := (same_lift (h true)).2.2.2.2
  omega

/-- Any additive use of a compensated bill gives zero exponent. -/
theorem compensation (F : ℤ → ℤ) (h : ∀ a b, F (a+b)=F a+F b) (c : ℤ) :
    F (-c)+F c=0 := by
  have z := h 0 0
  rw [zero_add] at z
  rw [← h,neg_add_cancel]
  omega

theorem pinned {e f : ℤ} (hf : same f) : same (e+f) ↔ same e := by
  unfold same at *; omega

theorem three (a b c : Bool) : ¬same (exp [a,b,c]) := by
  rw [same,endpoint]
  change ¬(3 : ℤ)%2=0
  decide

/-- Unreduced integral Fox action; reduce entries mod 3 at the ends. -/
abbrev Pair := ℤ × ℤ
def fox (e : ℤ) (v : Pair) : Pair :=
  (v.1 + e * (v.1 - v.2), v.2 + e * (v.1 - v.2))

theorem positive (a b : ℤ) : fox 1 (a,b) = (2*a-b,a) := by
  simp only [fox,Prod.mk.injEq]; constructor <;> ring

theorem negative (a b : ℤ) : fox (-1) (a,b) = (b,2*b-a) := by
  simp only [fox,Prod.mk.injEq]; constructor <;> ring

theorem fox_stack (e f : ℤ) (v : Pair) : fox f (fox e v) = fox (e+f) v := by
  simp only [fox,Prod.mk.injEq]; constructor <;> ring

def coloured (e : ℤ) := ∃ v : Pair,
  (v.1-v.2)%3 ≠ 0 ∧ ((fox e v).1-v.1)%3=0 ∧ ((fox e v).2-v.2)%3=0

theorem fox_test (e : ℤ) : coloured e ↔ e%3=0 := by
  constructor
  · rintro ⟨⟨a,b⟩,ne,h,_⟩
    change (a-b)%3 ≠ 0 at ne
    change (a+e*(a-b)-a)%3=0 at h
    rw [add_sub_cancel_left,Int.mul_emod] at h
    rcases (show (a-b)%3=1 ∨ (a-b)%3=2 by omega) with d | d <;> rw [d] at h <;> omega
  · intro h
    exact ⟨(1,0),by decide,by simp [fox,h],by simp [fox,h]⟩

theorem twins :
    exp [true,true] = 2 ∧ exp [true,false] = 0 ∧
    exp [true,true,true] = 3 ∧ exp [true,false,true] = 1 ∧
    coloured 3 ∧ ¬coloured 1 ∧ coloured 0 ∧ ¬coloured 2 := by
  simp only [fox_test]
  decide

end KnotRoundTrip.B2
