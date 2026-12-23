import OwnCylinder

/-! Parametrize all completions by the literal little-endian digits of the padded length. A comparison at a single long-tape coordinate is monotone in this numerical value. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
abbrev Word := List Bool
abbrev Digits (m : ℕ) := Fin m → Bool
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

def value : Word → ℕ
  | [] => 1
  | b::l => 2*value l+b.toNat
theorem spells (x : Word) : 2^x.length≤value x ∧ (value x).bits=x++[true] := by
  induction x with
  | nil => exact ⟨le_rfl,Nat.one_bits⟩
  | cons b xs ih =>
    have l := (Nat.two_pow_pos _).trans_le ih.1
    rw [value,List.length_cons,pow_succ]
    cases b
    · exact ⟨by omega,by rw [show Bool.toNat false=0 from rfl,add_zero,
        Nat.bit0_bits _ l.ne',ih.2];rfl⟩
    exact ⟨by omega,by rw [show Bool.toNat true=1 from rfl,Nat.bit1_bits,ih.2];rfl⟩

theorem higher (h : x[i]?=some false) (l : y[i]?=some true)
    (a : ∀ k, i<k → x[k]?=y[k]?) : value x<value y := by
  induction i generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp only [List.getElem?_cons_zero,Option.some.injEq,
      List.getElem?_nil] at h l
    all_goals try contradiction
    rename_i b u c v
    have g : u=v := by
      apply List.ext_getElem?
      intro n
      exact a (n+1) (Nat.succ_pos n)
    rw [value,value,g,h,l]
    simp
  | succ i ih =>
    cases x <;> cases y <;> simp only [List.getElem?_cons_succ,List.getElem?_nil] at h l
    all_goals try contradiction
    have p := ih h l (fun j e => a _ (Nat.succ_lt_succ e))
    rw [value,value]
    have z : ∀ b : Bool, b.toNat≤1 := by decide
    rename_i b w c v
    have := z b
    omega

theorem larger (h : ∀ i : Fin m, u i=true → v i=true) :
    value (List.ofFn u)≤value (List.ofFn v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have g := ih (u:=fun i => u i.succ) (v:=fun i => v i.succ) (fun _ => h _)
    have t := (by decide : ∀ a b : Bool, (a=true → b=true) → a.toNat≤b.toNat) _ _ (h 0)
    rw [List.ofFn_succ,List.ofFn_succ,value,value]
    omega

theorem above (i : Fin m) (h : u i=false) (l : v i=true)
    (a : ∀ j, i<j → u j=v j) : value (List.ofFn u)<value (List.ofFn v) := by
  apply higher (i:=i.val)
  · simp [i.isLt,h]
  · simp [i.isLt,l]
  intro k e
  by_cases b : k<m
  · simp [b,a ⟨k,b⟩ e]
  simp [b]

end Cube

end
end KnotRoundTrip.Next.OwnerRows
