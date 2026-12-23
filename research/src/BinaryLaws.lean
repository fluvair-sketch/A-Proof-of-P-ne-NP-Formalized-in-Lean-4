import Std

namespace BinaryLaws

abbrev Bin := Fin 2 → Fin 2 → Fin 2

def g (op : Bin) (a b c : Fin 2) : Fin 2 :=
  op (op a b) (op b c)

def Absorb (op : Bin) : Prop :=
  ∃ z, ∀ a, op z a = z ∧ op a z = z

def Left (op : Bin) : Prop :=
  ∀ a b c, g op a b c = op a b

def Right (op : Bin) : Prop :=
  ∀ a b c, g op a b c = op b c

def Skip (op : Bin) : Prop :=
  ∀ a b b' c, g op a b c = g op a b' c

def Stable (op : Bin) : Prop :=
  ∀ a b c d e, g op (g op a b c) (g op b c d) (g op c d e) = g op b c d

set_option maxHeartbeats 2000000 in
theorem classify (op : Bin) : Absorb op ∨ Left op ∨ Right op ∨ Skip op ∨ Stable op := by
  -- Read the four entries of the operation table in row-major order.
  let table (p q r s : Fin 2) : Bin := fun a b =>
    if a = 0 then (if b = 0 then p else q)
    else (if b = 0 then r else s)
  have repr : op = table (op 0 0) (op 0 1) (op 1 0) (op 1 1) := by
    have bit : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    funext a b
    rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;> rfl
  -- Quantifying over the four entries covers exactly the 16 possible tables.
  have allTables : ∀ p q r s : Fin 2,
      let f := table p q r s
      Absorb f ∨ Left f ∨ Right f ∨ Skip f ∨ Stable f := by
    simp only [table, Absorb, Left, Right, Skip, Stable]
    decide +kernel
  rw [repr]
  exact allTables (op 0 0) (op 0 1) (op 1 0) (op 1 1)

end BinaryLaws
