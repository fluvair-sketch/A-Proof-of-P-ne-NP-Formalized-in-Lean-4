import SlimWire
import ExitAddress

/-! The value 2^u is reserved as a sentinel in a u+1 bit slot.
Large positions are sent to that unused position, never to the
low bits of a real address. Tags and both letters are explicit. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

structure Fields (D : TMDesc) where
  time : ℕ
  heads : Meta D.toTM.Q
  loc : Addr
  ink : Ink

def full (w : ℕ) (s : Fields D) := query D w s.time s.heads s.loc s.ink
def slot (u : ℕ) (b : Bool) (a : Writable) : Writable :=
  if b then a else .work (2^u)
def adjust (u : ℕ) (b : Fin 2 → Bool) (a : Addr) : Addr := fun i => slot u (b i) (a i)
def reduced (u : ℕ) (b : Fin 2 → Bool) (s : Fields D) :=
  query D (u+1) s.time s.heads (adjust u b s.loc) s.ink

theorem addr (v : u+1≤w) (a : X → Writable) (b : Bool) :
    Route (w+1) (u+1+1) (fun x => keepAddressBits w (a x))
      (fun x => keepAddressBits (u+1) (slot u b (a x))) := by
  cases b with
  | false => exact const (keepAddressBits (u+1) (.work (2^u))) (fun _ => address_size _) (address_size _)
  | true =>
    simp only [slot,ite_true,Verdict.split]
    rw [Nat.add_comm w 1,Nat.add_comm (u+1) 1]
    exact concat (same (fun _ => rfl)) (low v _)

theorem control (D : TMDesc) (v : u+1≤w) :
    Route (5*w) (5*(u+1))
      (fun s : Fields D => typedInvHeader D w s.time s.heads)
      (fun s : Fields D => typedInvHeader D (u+1) s.time s.heads) := by
  rw [show 5*w=w+w+w+w+w by omega,show 5*(u+1)=(u+1)+(u+1)+(u+1)+(u+1)+(u+1) by omega]
  exact concat (concat (concat (concat (low v (Fields.time (D:=D)))
    (low v (fun s : Fields D => s.heads.state.val))) (low v (fun s : Fields D => s.heads.inputHead)))
    (low v (fun s : Fields D => s.heads.workHead))) (low v (fun s : Fields D => s.heads.outHead))

theorem typed (D : TMDesc) (v : u+1≤w) (b : Fin 2 → Bool) :
    Route (Coast.Native.width w) (Coast.Native.width (u+1)) (full (D:=D) w) (reduced u b) := by
  let a (z : Fields D) (i : Fin 2) := z.loc i
  have el (i : Fin 2) := addr v (fun z : Fields D => a z i) (b i)
  have ll (i : Fin 2) := same (f:=fun z : Fields D => initialValueBits (z.ink i))
    (w:=2) (fun _ => val_size _)
  have e := concat (concat (control D v) (concat (el 0) (el 1))) (concat (ll 0) (ll 1))
  have size (m : ℕ) : Coast.Native.width m=5*m+(m+1+(m+1))+(2+2) :=
    by unfold Coast.Native.width;omega
  rw [size,size]
  unfold full reduced
  simp only [format]
  exact e

def modes (u : ℕ) (a : Addr) : Fin 2 → Bool :=
  fun i => decide (addressAtMost (2^u-1) (a i))
theorem bound (u : ℕ) (a : Addr) (i : Fin 2) :
    addressAtMost (2^(u+1)-1) (adjust u (modes u a) a i) := by
  simp only [adjust,slot,modes,decide_eq_true_eq,Nat.pow_succ]
  have := Nat.two_pow_pos u
  split
  · next e => cases h : a i <;> rw [h] at e <;> simp only [addressAtMost] at e ⊢ <;> omega
  change 2^u≤2^u*2-1;omega

theorem project {l : Finset Writable} (h : ∀ z∈l, addressAtMost (2^u-1) z)
    (a : Addr) (i : Fin 2) :
    (adjust u (modes u a) a i=a i ∧ a i∈l) ∨ (adjust u (modes u a) a i∉l ∧ a i∉l) := by
  simp only [adjust,slot,modes,decide_eq_true_eq]
  split
  · by_cases m : a i∈l
    · exact .inl ⟨rfl,m⟩
    exact .inr ⟨m,m⟩
  next t =>
    refine .inr ⟨fun z => ?_,mt (h _) t⟩
    have k : 2^u≤2^u-1 := h _ z
    have := Nat.two_pow_pos u;omega

end
end KnotRoundTrip.Next.Shore.Slim
