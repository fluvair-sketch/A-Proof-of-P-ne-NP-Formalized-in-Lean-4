import OwnBatch
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-! Single-output lookup on existing wires. Build all low-input
functions by recursively selecting between two already shared functions,
and decode all high words by a shared binary tree. The final selection
uses one implication per high word and their conjunction. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C : RawCircuit} {b : ℕ}

namespace Rom

abbrev Word (b : ℕ) := Fin b → Bool

theorem words (b : ℕ) : (Finset.univ : Finset (Word b)).card = 2^b := by
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem tables (b : ℕ) : (Finset.univ : Finset (Word b → Bool)).card = 2^(2^b) := by
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,← Finset.card_univ,words]

private theorem at_zero (x y : Word 0) : x = y := by
  funext i
  exact Fin.elim0 i

private theorem match_bit {u : X → Bool} (h : Has S C (fun x => u x = true)) (r : Bool) :
    Calc S C 1 (fun x => u x = r) := by
  cases r
  · apply h.calc.neg.adjust le_rfl
    simp
  exact h.calc.raise (by decide)

theorem decode_words (top : C.TopologicallyWellFormed S.w) (g : X → Word b)
    (h : ∀ i, Has S C (fun x => g x i = true)) :
    ∃ D, More S C D (4*2^b) ∧ ∀ v : Word b, Has S D (fun x => g x = v) := by
  induction b with
  | zero =>
    obtain ⟨D,d,t⟩ := (constant S C True).make top
    exact ⟨D,d.le (by decide),fun v => t.change (fun x => iff_of_true trivial (at_zero _ _))⟩
  | succ b ih =>
    obtain ⟨D,d,ready⟩ := ih (fun x => Fin.tail (g x)) (fun i => h i.succ)
    have each (v : Word (b+1)) : Calc S D 2 (fun x => g x = v) := by
      have first := match_bit (u := fun x => g x 0) (d.keep (h 0)) (v 0)
      apply ((ready (Fin.tail v)).calc.and first).adjust le_rfl
      intro x
      constructor
      · rintro ⟨tail,start⟩
        funext i
        exact Fin.cases start (fun j => congrFun tail j) i
      intro eq
      rw [eq]
      exact ⟨rfl,rfl⟩
    obtain ⟨E,e,r⟩ := batch (P := fun v x => g x = v) Finset.univ (fun v _ => each v) d.top
    rw [words] at e
    exact ⟨E,(d.trans e).le (by rw [pow_succ]; omega),fun v => r _ (Finset.mem_univ v)⟩

/-- Each (b+1)-input table takes at most four new gates after all
b-input tables are available, no matter how often they are reused. -/
theorem all_tables (top : C.TopologicallyWellFormed S.w) (g : X → Word b)
    (h : ∀ i, Has S C (fun x => g x i = true)) :
    ∃ D, More S C D (8*2^(2^b)) ∧
      ∀ f : Word b → Bool, Has S D (fun x => f (g x) = true) := by
  induction b with
  | zero =>
    have each (f : Word 0 → Bool) : Calc S C 1 (fun x => f (g x) = true) := by
      apply (constant S C (f (fun _ => false) = true)).adjust le_rfl
      intro x
      rw [at_zero (g x) (fun _ => false)]
    obtain ⟨D,d,r⟩ := batch (P := fun f x => f (g x) = true)
      (Finset.univ : Finset (Word 0 → Bool)) (fun f _ => each f) top
    rw [tables] at d
    exact ⟨D,d.le (by decide),fun f => r _ (Finset.mem_univ f)⟩
  | succ b ih =>
    obtain ⟨D,d,ready⟩ := ih (fun x => Fin.tail (g x)) (fun i => h i.succ)
    have first := d.keep (h 0)
    have each (f : Word (b+1) → Bool) : Calc S D 4 (fun x => f (g x) = true) := by
      let branch (a : Bool) : Word b → Bool := fun y => f (Fin.cons a y)
      have left := first.calc.neg.and (ready (branch false)).calc
      have right := first.calc.and (ready (branch true)).calc
      apply (left.or right).adjust le_rfl
      intro x
      have e : f (g x) = branch (g x 0) (Fin.tail (g x)) :=
        congrArg f (Fin.cons_self_tail (g x)).symm
      rw [e]
      cases g x 0 <;> simp
    obtain ⟨E,e,r⟩ := batch (P := fun f x => f (g x) = true)
      (Finset.univ : Finset (Word (b+1) → Bool)) (fun f _ => each f) d.top
    rw [tables] at e
    have power : 2^(2^b+1) ≤ (2:ℕ)^(2^(b+1)) :=
      Nat.pow_le_pow_right (by decide) (by have := Nat.two_pow_pos b; rw [pow_succ]; omega)
    rw [pow_succ] at power
    exact ⟨E,(d.trans e).le (by omega),fun f => r _ (Finset.mem_univ f)⟩

def cost (d l : ℕ) := 8*2^(2^l) + 6*2^d + 1

theorem compose {d l : ℕ} (high : X → Word d) (low : X → Word l)
    (hi : ∀ i, Has S C (fun x => high x i = true))
    (lo : ∀ i, Has S C (fun x => low x i = true)) (f : Word d → Word l → Prop) :
    Calc S C (cost d l) (fun x => f (high x) (low x)) := by
  intro D n start
  obtain ⟨E,e,bank⟩ := all_tables start.top low (fun i => start.keep (lo i))
  obtain ⟨F,r,decoder⟩ := decode_words e.top high (fun i => e.keep (start.keep (hi i)))
  have chosen (v : Word d) : Has S F (fun x => f v (low x)) :=
    (r.keep (bank (fun y => decide (f v y)))).change (fun _ => decide_eq_true_iff)
  have select := Bus.all (P := fun v x => high x = v → f v (low x))
    (Finset.univ : Finset (Word d)).toList
    (fun v _ => (decoder v).calc.imp (chosen v).calc)
  obtain ⟨G,m,result⟩ := select.make r.top
  rw [Finset.length_toList,words] at m
  refine ⟨G,((e.trans r).trans m).le (by unfold cost; omega),result.change ?_⟩
  intro x
  exact ⟨fun a => a (high x) (by simp) rfl,fun a v _ eq => eq ▸ a⟩

/-- Take the smallest l with b+1 ≤ 4·2^l. Even at b=0 the low bank
has at most twice the number of high addresses. -/
theorem split (b : ℕ) : ∃ d l, b = d+l ∧ cost d l * (b+1) ≤ 128*2^b := by
  let P := fun l : ℕ => b+1 ≤ 4*2^l
  have upper : P b := by
    have h : b < 2^b := Nat.lt_two_pow_self
    unfold P
    omega
  have ex : ∃ l, P l := ⟨b,upper⟩
  let l := Nat.find ex
  have le : l ≤ b := Nat.find_min' ex upper
  have fit : b+1 ≤ 4*2^l := Nat.find_spec ex
  let d := b-l
  have sum : b = d+l := (Nat.sub_add_cancel le).symm
  have small : 2^l ≤ d+1 := by
    cases h : l with
    | zero => simp
    | succ i =>
      have prev : ¬ (b+1 ≤ 4*2^i) := Nat.find_min ex (show i < l by omega)
      have s : i+1 < 2^(i+1) := Nat.lt_two_pow_self
      rw [pow_succ] at s ⊢
      omega
  have paid : cost d l ≤ 23*2^d := by
    have t : 2^(2^l) ≤ (2:ℕ)^(d+1) := Nat.pow_le_pow_right (by decide) small
    rw [pow_succ] at t
    have := Nat.two_pow_pos d
    unfold cost
    omega
  refine ⟨d,l,sum,?_⟩
  calc
    _ ≤ 23*2^d * (4*2^l) := Nat.mul_le_mul paid fit
    _ = 92*2^b := by rw [sum,pow_add]; ring
    _ ≤ 128*2^b := Nat.mul_le_mul_right _ (by decide)

end Rom

theorem rom (g : X → Fin b → Bool) (h : ∀ i, Has S C (fun x => g x i = true))
    (f : (Fin b → Bool) → Prop) :
    ∃ n, Calc S C n (fun x => f (g x)) ∧ n*(b+1) ≤ 128*2^b := by
  obtain ⟨d,l,rfl,fee⟩ := Rom.split b
  let high := fun x (i : Fin d) => g x (Fin.castAdd l i)
  let low := fun x (i : Fin l) => g x (Fin.natAdd d i)
  have merge (x) : Fin.append (high x) (low x) = g x := by
    refine funext (Fin.addCases (fun i => ?_) fun i => ?_)
    · rw [Fin.append_left]
    rw [Fin.append_right]
  refine ⟨_,?_,fee⟩
  apply (Rom.compose (S := S) (C := C) high low (fun _ => h _) (fun _ => h _)
    (fun u v => f (Fin.append u v))).adjust le_rfl
  intro x
  rw [merge]

theorem rom_cap (g : X → Fin b → Bool) (h : ∀ i, Has S C (fun x => g x i = true))
    (f : (Fin b → Bool) → Prop) :
    Calc S C (128*2^b/(b+1)) (fun x => f (g x)) := by
  obtain ⟨_,a,price⟩ := rom g h f
  exact a.raise ((Nat.le_div_iff_mul_le (Nat.succ_pos b)).mpr price)

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.rom
#print axioms CoastlineQ.Own.Bus.rom_cap
