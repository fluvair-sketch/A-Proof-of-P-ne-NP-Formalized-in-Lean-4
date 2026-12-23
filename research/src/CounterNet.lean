import AskGate
import Mathlib.Data.Fin.Tuple.Basic

/-! A real two-output counterexample circuit. Its two bits are verification
of the proposed original witness and verification of the altered circuit.
We count all copies of the verifier in this separate self-test. -/
namespace GateSelf
namespace Net
variable {m n o d : ℕ}

def src (i : Fin n) : Wire n := Wire.unit i.succ
@[simp] theorem src_eval (i : Fin n) (x : Vec n) : Wire.eval (src i) x = x i := by simp [src]

def chain : {n : ℕ} → Net m n → (Fin d → Wire n) → Net o (d+m) → Net o n
  | _, .done out, p, C => C.rewire (Fin.append p out)
  | _, .gate l r more, p, C => .gate l r (more.chain (fun i => Wire.shift (p i)) C)

theorem chain_eval (A : Net m n) (p : Fin d → Wire n) (C : Net o (d+m)) (x : Vec n) :
    (A.chain p C).run x = C.run (Fin.append (fun i => Wire.eval (p i) x) (A.run x)) := by
  induction A with
  | done out =>
    rw [chain,run_rewire]
    apply congrArg C.run
    funext i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,run]
  | gate l r more ih => simp only [chain,run,ih,Wire.eval_shift]

theorem chain_cost (A : Net m n) (p : Fin d → Wire n) (C : Net o (d+m)) :
    (A.chain p C).cost = A.cost + C.cost := by
  induction A with
  | done out => simp [chain,cost]
  | gate _ _ _ ih => simp only [chain,cost,ih]; omega

def leftOnly (A : Net m n) (d : ℕ) : Net m (n+d) :=
  A.rewire (fun i => src (Fin.castAdd d i))

@[simp] theorem left_eval (A : Net m n) (x : Vec n) (w : Vec d) :
    (A.leftOnly d).run (Fin.append x w) = A.run x := by
  simp [leftOnly,run_rewire]

def joinBits (A B : Net 1 n) : Net 2 n :=
  A.chain src ((B.leftOnly 1).chain (fun i : Fin 1 => src (Fin.natAdd n i)) (.done src))

theorem join_eval (A B : Net 1 n) (x : Vec n) :
    (A.joinBits B).run x = Fin.append (A.run x) (B.run x) := by
  simp only [joinBits,chain_eval,src_eval,Fin.append_right,left_eval,run]

theorem join_cost (A B : Net 1 n) :
    (A.joinBits B).cost = A.cost + B.cost := by
  simp [joinBits,chain_cost,leftOnly,cost]
end Net

namespace Site
variable {n o k : ℕ}

def verified (V : Net 1 (n+o)) (x : Vec n) (w : Vec o) := V.run (Fin.append x w) 0 = 1

def counterNet (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k) : Net 2 (n+o) :=
  V.joinBits (((s.bypass a).chain Net.src V).leftOnly o)

/-- The query network is not part of the price of the original circuit. -/
theorem counter_cost (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k) :
    (s.counterNet V a).cost + 1 = s.original.cost + 2 * V.cost := by
  rw [counterNet,Net.join_cost,Net.leftOnly,Net.cost_rewire,Net.chain_cost]
  have h := s.cost_bypass a
  omega

theorem counter_semantics (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k) (x : Vec n) (w : Vec o) :
    let y := (s.counterNet V a).run (Fin.append x w)
    (y 0 = 1 ∧ y 1 ≠ 1) ↔ verified V x w ∧ ¬ verified V x ((s.bypass a).run x) := by
  simp only [counterNet,Net.join_eval,Net.left_eval,Net.chain_eval,Net.src_eval,verified]
  rfl

theorem counter_iff (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k) (x : Vec n) :
    s.Fails (verified V) a x ↔ ∃ w : Vec o,
      let y := (s.counterNet V a).run (Fin.append x w)
      y 0 = 1 ∧ y 1 ≠ 1 := by
  exact exists_congr fun w => (s.counter_semantics V a x w).symm
end Site
end GateSelf
