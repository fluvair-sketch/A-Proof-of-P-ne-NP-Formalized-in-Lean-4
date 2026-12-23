import FoldFields

/-! Native addresses have a delimiter between the doubled binary
symbols 00 and 11. Premature termination has to be tested, even
with a correct comparison of all padded Boolean assignments. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

def block (w : W) (n : ℕ) := doubleBits w++true::false::List.replicate n true
def prior (x y : W) (i : ℕ) := ∀ j < i, Assignment.get x j=Assignment.get y j
def ahead (x y : W) := ∀ i<x.length, prior x y i →
  Assignment.get x i=true → Assignment.get y i=true
theorem tail {a b : Bool} (f : a=b) (e : prior x y i) : prior (a::x) (b::y) (i+1) := by
  intro j t
  cases j with
  | zero => exact f
  | succ j => exact e j (Nat.lt_of_succ_lt_succ t)

theorem compare_block (x y : W) (i j : ℕ) (l : x.length≤y.length)
    (n : x.length=y.length → i=j) (t : x.length<y.length → Assignment.get y x.length=true)
    (h : ahead x y) : block x i≤block y j := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rw [n rfl]
    | cons b y =>
      have v : b=true := t (by simp)
      subst b
      simp only [block,show doubleBits []=[] from rfl,List.nil_append,
        doubleBits_cons,List.cons_append]
      exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      have f : a=true → b=true := h 0 (Nat.succ_pos _) (fun _ p => (Nat.not_lt_zero _ p).elim)
      simp only [block,doubleBits_cons,List.cons_append]
      by_cases e : a=b
      · subst b
        apply Shape.prepend_le
        apply Shape.prepend_le
        apply ih y (Nat.le_of_succ_le_succ l) (fun u => n (congrArg Nat.succ u)) (fun u => t (Nat.succ_lt_succ u))
        exact fun k u p => h (k+1) (Nat.succ_lt_succ u) (tail rfl p)
      have p : a=false := Bool.eq_false_iff.mpr (fun v => e (v.trans (f v).symm))
      have q : b=true := Bool.eq_true_of_not_eq_false (fun v => e (p.trans v.symm))
      subst a;subst b
      exact le_of_lt (List.Lex.rel (by decide : false<true))
theorem cap (l : x.length≤y.length) (t : x.length<y.length → Assignment.get y x.length=true)
    (h : ahead x y) (n : ℕ) : Shape.encode n x≤Shape.encode n y :=
  Shape.prepend_le (compare_block x y (n-(2*x.length+3)) (n-(2*y.length+3)) l
    (fun e => by rw [e]) t h)

theorem earlier (x y : W) (i k l : ℕ) (p : i<x.length) (q : i<y.length)
    (t : prior x y i) (u : Assignment.get x i=false) (v : Assignment.get y i=true) :
    block x k<block y l := by
  induction i generalizing x y with
  | zero =>
    rcases x with _|⟨a,x⟩
    · contradiction
    rcases y with _|⟨b,y⟩
    · contradiction
    change a=false at u;change b=true at v
    subst a;subst b
    simp only [block,doubleBits_cons,List.cons_append]
    exact List.Lex.rel (by decide : false<true)
  | succ i ih =>
    rcases x with _|⟨a,x⟩
    · contradiction
    rcases y with _|⟨b,y⟩
    · contradiction
    have e : a=b := t _ (Nat.succ_pos _)
    subst b
    simp only [block,doubleBits_cons,List.cons_append]
    exact List.Lex.cons (List.Lex.cons (ih x y (Nat.lt_of_succ_lt_succ p)
      (Nat.lt_of_succ_lt_succ q) (fun j h => t (j+1) (Nat.succ_lt_succ h)) u v))
theorem beats (p : i<x.length) (q : i<y.length) (t : prior x y i)
    (u : Assignment.get x i=false) (v : Assignment.get y i=true) (n : ℕ) :
    Shape.encode n x<Shape.encode n y :=
  List.Lex.cons (earlier x y i _ _ p q t u v)
end
end KnotRoundTrip.Next.Overall.Fold
