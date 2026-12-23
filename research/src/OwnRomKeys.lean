import OwnRomData
import Complexitylib.Circuits.BitString

/-! A list of zero-cost wires for each component of the local key.
Conversion to the fixed-length ROM input is only a reindexing. -/
namespace CoastlineQ.Own.Keys
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
open Bus (Inputs Reading Field Has)
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {n m w b : ℕ} {D : TMDesc}

private structure Lines (S : Inputs X) (n : ℕ) (f : X → Bits) : Prop where
  len : ∀ x, (f x).length = n
  at_bit : ∀ j < n, Has S [] (fun x => (f x)[j]? = some true)

private theorem Lines.join {f g : X → Bits} (a : Lines S n f) (c : Lines S m g) :
    Lines S (n+m) (fun x => f x ++ g x) := by
  refine ⟨fun x => by rw [List.length_append,a.len,c.len],?_⟩
  intro j hj
  by_cases before : j < n
  · apply (a.at_bit j before).change
    intro x
    rw [List.getElem?_append_left (by rw [a.len]; exact before)]
  apply (c.at_bit (j-n) (by omega)).change
  intro x
  rw [List.getElem?_append_right (by rw [a.len]; omega),a.len]

private theorem num {v : X → ℕ} (a : Field S [] w v) (l : b ≤ w) :
    Lines S b (fun x => Nat.toBits b (v x)) := by
  refine ⟨fun _ => Nat.length_toBits ..,?_⟩
  intro j hj
  have pos : b-1-j < b := by omega
  apply (a.reads (b-1-j) (pos.trans_le l)).change
  intro x
  have eq := Bus.digit (v x) pos
  rw [show b-1-(b-1-j) = j by omega] at eq
  simp only [Bus.Digit,eq,Option.some.injEq,decide_eq_true_eq]

private theorem addr (l : b ≤ w) (i : Fin 2) :
    Lines (Bus.panel D w) (b+1) (fun x => keepAddressBits b (x.a i)) := by
  have top := Bus.initial (Bus.panel D w)
  have tag := Bus.side (D := D) (w := w) i top
  have word := num (Bus.number (D := D) (w := w) i top) l
  have eq (x : Reading D w) : keepAddressBits b (x.a i) =
      Bus.isOut (x.a i) :: Nat.toBits b (Bus.addrNo D w i x) := by
    unfold Bus.addrNo
    cases x.a i <;> rfl
  refine ⟨fun _ => address_size _,?_⟩
  intro j lt
  cases j with
  | zero =>
    apply tag.change
    intro x
    rw [eq]
    simp
  | succ j =>
    apply (word.at_bit j (by omega)).change
    intro x
    rw [eq,List.getElem?_cons_succ]

private theorem ink (D : TMDesc) (w : ℕ) (i : Fin 2) :
    Lines (Bus.panel D w) 2 (fun x => initialValueBits (x.v i)) := by
  refine ⟨fun _ => val_size _,?_⟩
  intro j lt
  apply Bus.slice (i := j) (Bus.initial (Bus.panel D w)) (Bus.ink_at D w i)
  · change Bus.letterPos w i + j < width w
    unfold Bus.letterPos width
    split <;> omega
  intro x
  have small : j < (initialValueBits (x.v i)).length := by rw [val_size]; exact lt
  simp [small]

private theorem key_lines (fit : D.w < w) (l : b ≤ w) :
    Lines (Bus.panel D w) (arity D b) (key D w b) := by
  have top := Bus.initial (Bus.panel D w)
  have t := num (Bus.time (D := D) (w := w) top) l
  have q := num (Bus.state (D := D) (w := w) top fit) (show D.w+1 ≤ w from fit)
  have h := num (Bus.work (D := D) (w := w) top) l
  have o := num (Bus.out (D := D) (w := w) top) l
  have lines := (((((((t.join q).join h).join o).join (addr l 0)).join (addr l 1)).join
    (ink D w 0)).join (ink D w 1))
  have size : b+(D.w+1)+b+b+(b+1)+(b+1)+2+2 = arity D b := by unfold arity; omega
  rw [size] at lines
  exact lines

theorem compile (fit : D.w < w) (l : b ≤ w) (f : Bits → Prop) :
    Bus.Calc (Bus.panel D w) [] (128*2^(arity D b)/(arity D b+1))
      (fun x => f (key D w b x)) := by
  let g := fun x => BitString.ofList (key D w b x) (key_length D w b x)
  have wires := key_lines fit l
  have read (i : Fin (arity D b)) : Has (Bus.panel D w) [] (fun x => g x i = true) := by
    apply (wires.at_bit i.val i.isLt).change
    intro x
    have pos : i.val < (key D w b x).length := by rw [key_length]; exact i.isLt
    simp only [List.getElem?_eq_getElem pos,Option.some.injEq]
    rfl
  apply (Bus.rom_cap g read (fun v => f (BitString.toList v))).adjust le_rfl
  intro x
  rw [show BitString.toList (g x) = key D w b x from BitString.toList_ofList _ _]

end
end CoastlineQ.Own.Keys
#print axioms CoastlineQ.Own.Keys.compile
