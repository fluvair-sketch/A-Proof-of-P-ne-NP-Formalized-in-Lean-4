import TandemBoards

/-! A local alternative to duplicated independent witnesses.
One panel uses even parity. Its partner uses odd parity together
with 000. Each has all pair projections. They meet only at zero. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}

abbrev Cell := Port ⊕ (Place × Bool)
def couple (d x y z : Bool) := (y ^^ z)=(x ^^ (!d)) ∨
    d=false ∧ x=false ∧ y=false ∧ z=false
theorem close {x y z : Bool} : couple true x y z ∧ couple false x y z ↔
    x=false ∧ y=false ∧ z=false := by
  unfold couple
  cases x <;> cases y <;> cases z <;> decide

def root (i : Place) : Port := .inr (i,false)
def installed (d : Bool) (f : ℕ → Block) (n : ℕ) (v : Cell → Bool) :=
  panel d f n (fun x => v (.inl x)) ∧
    ∀ j<n, ∀ i : Fin 3,
      couple d (v (.inl (root (j,i)))) (v (.inr ((j,i),false))) (v (.inr ((j,i),true)))

def change (d : Bool) : Cell → Bool
  | .inl _ => false
  | .inr (_,b) => (!d) && b
def shift (d : Bool) (v : Cell → Bool) (x : Cell) := v x ^^ change d x
theorem shift_ok {v : Cell → Bool} (g : Tandem.link (panel d f n) root v) :
    installed d f n (shift d v) := by
  constructor
  · simpa only [shift,change,Bool.xor_false] using g.1
  intro j _ i
  left
  have q := g.2 (j,i)
  simp only [shift,change,Bool.and_false,Bool.and_true,Bool.xor_false]
  rw [←q,Bool.xor_assoc]

theorem covers (d : Bool) (f : ℕ → Block) (n : ℕ) : Covers (installed d f n) := by
  have t := Tandem.pairs (Tandem.complete d f n) root
  intro i j a b h
  obtain ⟨v,g,p,q⟩ := t i j (a ^^ change d i) (b ^^ change d j)
    (fun e => by rw [e,h e])
  refine ⟨_,shift_ok g,?_,?_⟩
  · simp [shift,p]
  simp [shift,q]

def ignored : Cell → Prop
  | .inl (.inl (.inl _)) => True
  | _ => False
theorem invisible {u v : Cell → Bool} (g : installed false f n u)
    (h : ∀ x, ¬ignored x → v x=u x) : installed false f n v := by
  refine ⟨⟨fun _ _ e => (Bool.false_ne_true e).elim,?_⟩,?_⟩
  · intro j l i
    simp only [reference,Bool.false_eq_true,ite_false]
    rw [h _ (by simp [ignored]),h (.inl (.inr ((j,i),true))) (by simp [ignored]),
      h (.inl (.inl (.inr (j,i)))) (by simp [ignored])]
    exact g.1.2 j l i
  intro j l i
  rw [h _ (by simp [root,ignored]),h (.inr ((j,i),false)) (by simp [ignored]),
    h (.inr ((j,i),true)) (by simp [ignored])]
  exact g.2 j l i

end
end KnotRoundTrip.Next.Shore.Triplet
