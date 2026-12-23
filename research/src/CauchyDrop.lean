import CarrierOrder

/-! # Move the Chapter 3 code to the proof side of a crossed plate

The public program is not modified. Encoding takes place on the exact
binary readouts after extraction. Odd contraction determines the relative
filling, not necessarily the two representatives separately.
-/
namespace CauchyDrop
open Weave.OddCube Weave.Cauchy
open scoped Classical
noncomputable section

def pack (r : Filling) := encode r

theorem eq_iff (r s : Filling) : pack r = pack s ↔ r=s :=
  ⟨encode_injective,fun e => e ▸ rfl⟩

theorem zero_iff (r : Filling) : pack r = 0 ↔ ∀ i, r i=false := by
  change pack r=pack (fun _ => false) ↔ _
  rw [eq_iff];exact ⟨fun e i => congrFun e i,fun e => funext e⟩

theorem one_iff (r : Filling) : pack r = 1 ↔ ∀ i, r i=true := by
  rw [pack,encode_eq_one];exact ⟨fun e i => congrFun e i,fun e => funext e⟩

/-- The external field word determines the eight contracted bits. -/
theorem at_every_row {r s : Filling} (i : Corner) : half r i = half s i ↔ r=s := by
  constructor
  · intro e
    have shift : conv r (point i) = conv s (point i) := by
      rw [conv_point,conv_point];exact encode_injective e
    rw [conv_comm r,conv_comm s] at shift
    have odd : Odd (point i) := by
      rcases i with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> rfl
    exact conv_cancel_left odd shift
  · rintro rfl;rfl

def kernel (r s : Filling) := encode (conv r s)

theorem anchor {r : Filling} (odd : Odd r) (s t : Filling) :
    kernel r s = kernel r t ↔ s=t :=
  ⟨fun e => conv_cancel_left odd (encode_injective e),by rintro rfl;rfl⟩

/-- An arbitrary outside change of coordinates preserves the identity
when BOTH maps are checked on the pertinent messages. -/
theorem outside {X Y : Type} (D : X → Y) (J : Y → X) (k : Y → Y)
    (plate : ∀ y, D (J y) = y) (inv : ∀ y, k (k y) = y) (y : Y) :
    D (J (k y))=k y ∧ k (D (J (k y)))=y := by rw [plate,inv];exact ⟨rfl,rfl⟩

/-- One proof-side word checks an entire vector of actual output bits. -/
theorem exact_port {X : Type} (D : X → Filling) (J : Filling → X)
    (plate : ∀ y, D (J y)=y) (i : Corner) (v w : Filling) :
    half (D (J v)) i = half w i ↔ v=w := by rw [plate,at_every_row]
end
end CauchyDrop
