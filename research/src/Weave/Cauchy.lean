import Weave.KernelConstants
import Weave.OddCube
import Weave.SharedFaces

/-!
A concrete eight-column certificate.  Only the coefficient table is finite-checked;
the statements about an arbitrary odd filling and an arbitrary list of reports
are deductions from linearity and the involution. Each word is in a fixed
12-bit coordinate system, so the public sum below is bitwise XOR.
-/
namespace Weave.Cauchy
open Weave.OddCube
open Weave.SharedFaces (all8 count_eq_one perm_all8_of_mem sum4 zero three_cubes)
open Weave.KernelConstants (kappa)

abbrev Word := BitVec 12

def pick (u : Bool) (k : Word) : Word := if u then k else 0

def encodeAt : List Corner → Filling → Word
  | [], _ => 0
  | v :: vs, f => pick (f v) (kappa v) ^^^ encodeAt vs f

def encode (f : Filling) : Word := encodeAt all8 f

private theorem pick_xor (a b : Bool) (k : Word) :
    pick (bitXor a b) k = (pick a k ^^^ pick b k) := by
  cases a <;> cases b <;> simp [pick, bitXor]

private theorem encodeAt_xor (vs : List Corner) (f g : Filling) :
    encodeAt vs (fun x => bitXor (f x) (g x)) = (encodeAt vs f ^^^ encodeAt vs g) := by
  induction vs with
  | nil => simp [encodeAt]
  | cons v vs ih =>
    rw [encodeAt, encodeAt, encodeAt, pick_xor, ih]
    ac_rfl

theorem encode_xor (f g : Filling) :
    encode (fun x => bitXor (f x) (g x)) = (encode f ^^^ encode g) :=
  encodeAt_xor all8 f g

/- Small certificate of unique representation of 1. The numeric coefficients
are convertible to the table whose multiplication certificates are checked in
`KernelConstants`. No enumeration of permutations or of 8^8 report maps. -/
set_option maxHeartbeats 2800000 in
private theorem eight_columns (a b c d e f g h : Bool) :
    pick a 129 ^^^ (pick b 254 ^^^ (pick c 2324 ^^^ (pick d 3354 ^^^
    (pick e 2831 ^^^ (pick f 1031 ^^^ (pick g 653 ^^^ (pick h 2549 ^^^ 0))))))) = (1 : Word) ↔
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true ∧ h = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> cases h <;> decide

theorem encode_eq_one (f : Filling) : encode f = 1 ↔ f = (fun _ => true) := by
  constructor
  · intro h
    have p := (eight_columns (f (false,false,false)) (f (false,false,true))
      (f (false,true,false)) (f (false,true,true)) (f (true,false,false))
      (f (true,false,true)) (f (true,true,false)) (f (true,true,true))).mp h
    rcases p with ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
    funext x
    rcases x with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> assumption
  · rintro rfl
    rfl

/-- Knowing the normalized one-column test suffices for all collisions. -/
theorem encode_injective {f g : Filling} (h : encode f = encode g) : f = g := by
  have h' : encode (fun x => bitXor (bitXor (f x) (g x)) true) = 1 := by
    rw [encode_xor (fun x => bitXor (f x) (g x)) (fun _ => true),
        encode_xor f g, h, BitVec.xor_self, BitVec.zero_xor]
    rfl
  have eq := (encode_eq_one _).mp h'
  funext v
  have hv : bitXor (bitXor (f v) (g v)) true = true := congrFun eq v
  cases a : f v <;> cases b : g v <;> simp [a,b,bitXor] at hv ⊢

/-- Half weave H_f(t) = sum_v κ(v) f(v+t). -/
def half (f : Filling) (t : Corner) : Word := encode (fun v => f (add v t))

def point (t : Corner) : Filling := fun x => delta (add x t)

private theorem point_eq (t x : Corner) : point t x = (t == x) := by
  rcases t with ⟨a,b,c⟩
  rcases x with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem conv_point (f : Filling) (t : Corner) :
    conv f (point t) = (fun v => f (add v t)) := by
  funext v
  calc
    conv f (point t) v = conv f delta (add v t) := by
      unfold conv point
      apply congrArg parity
      funext x
      rw [add_comm (add x v) t, add_swap t x v, add_comm t v]
    _ = f (add v t) := by rw [conv_comm, delta_conv]

/-- An actual (possibly repeating) list of reports is tested, not a promised
permutation. -/
def scan (f : Filling) : List Corner → Word
  | [] => 0
  | t :: xs => half f t ^^^ scan f xs

def hits (xs : List Corner) : Filling := fun v => xs.count v % 2 == 1

private theorem flip_count (n : Nat) (b : Bool) :
    ((n + (if b then 1 else 0)) % 2 == 1) = bitXor b (n % 2 == 1) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rw [Nat.add_mod]
  rcases h with h | h <;> cases b <;> rw [h] <;> rfl

theorem hits_cons (t : Corner) (xs : List Corner) :
    hits (t::xs) = (fun v => bitXor (point t v) (hits xs v)) := by
  funext v
  simp only [hits, point_eq, List.count_cons, flip_count]

theorem scan_as_code (f : Filling) (xs : List Corner) :
    scan f xs = encode (conv f (hits xs)) := by
  induction xs with
  | nil =>
    have h : hits [] = (fun _ => false) := by funext v; simp [hits]
    rw [h, conv_const]
    simp only [Bool.and_false]
    rfl
  | cons t xs ih =>
    rw [scan, ih, hits_cons, conv_xor_right, encode_xor, conv_point]
    rfl

/-- Without the list-length hypothesis the exact conclusion is odd multiplicity. -/
theorem scan_eq_one_iff_odd_counts {f : Filling} (hf : Odd f) (xs : List Corner) :
    scan f xs = 1 ↔ hits xs = (fun _ => true) := by
  rw [scan_as_code, encode_eq_one]
  constructor
  · intro h
    exact conv_cancel_left hf (h.trans (conv_true hf).symm)
  · intro h
    rw [h, conv_true hf]

/-- Strong kernel test: one normalized word equality is exactly a permutation. -/
theorem scan_eq_one_iff_perm {f : Filling} (hf : Odd f) {xs : List Corner}
    (hlen : xs.length = 8) : scan f xs = 1 ↔ xs.Perm all8 := by
  rw [scan_eq_one_iff_odd_counts hf]
  constructor
  · intro h
    apply perm_all8_of_mem hlen
    intro v
    apply Classical.byContradiction
    intro hn
    have hv : hits xs v = true := congrFun h v
    simp [hits, List.count_eq_zero_of_not_mem hn] at hv
  · intro h
    funext v
    simp [hits, count_eq_one h v]

/-- Three certified rows share their first four *actual* values. No affine
assumption, circuit budget or choice of a preferred winner enters this lemma. -/
theorem three_scans_force {w : Filling} (hw : Odd w)
    {a b c d e e₁ e₂ e₃ f f₁ f₂ f₃ g g₁ g₂ g₃ : Corner}
    (he : scan w [a,b,c,d,e,e₁,e₂,e₃] = 1)
    (hf : scan w [a,b,c,d,f,f₁,f₂,f₃] = 1)
    (hg : scan w [a,b,c,d,g,g₁,g₂,g₃] = 1) :
    (sum4 a b c d, sum4 a e f g) ≠ (zero, zero) := by
  exact three_cubes ((scan_eq_one_iff_perm hw rfl).mp he)
    ((scan_eq_one_iff_perm hw rfl).mp hf) ((scan_eq_one_iff_perm hw rfl).mp hg)

end Weave.Cauchy
