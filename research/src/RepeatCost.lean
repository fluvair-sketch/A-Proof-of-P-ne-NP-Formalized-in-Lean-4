import RepeatProgram

/-! Exact bit cost of the redundant input and a choice of
polynomially bounded repetition count for an arbitrary fixed
sublinear rational power. All bounds use the *enlarged* board. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Repeat
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R V : Bits → Bits} {T W B : Bits → ℕ}

theorem width (n r : ℕ) :
    (stream n r).encode.length=(3*n^2+11*n)*r := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    have k (s : ℕ) : (CNF.encode (List.replicate s (copy n))).length=(6*n+14)*s := by
      induction s with
      | zero => simp
      | succ s h =>
        rw [List.replicate_succ,CNF.encode_cons,List.length_append,List.length_append,h]
        simp only [copy,Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,
          Lit.pos,Lit.negVar,List.length_cons,List.length_nil]
        ring
    have e : stream (n+1) r=stream n r++List.replicate r (copy n) := by
      rw [stream,stream,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [e,CNF.encode_append,List.length_append,k,ih]
    ring
theorem length (x : Bits) (r : ℕ) :
    (packet r x).length=12+3*((3*(span x)^2+11*span x)*r+(raw x).encode.length) := by
  rw [(meaning r x).2.2.1,pad,CNF.encode_append,List.length_append,width]

theorem bounds (x : Bits) (h : 0<r) :
    r≤(packet r x).length ∧ (packet r x).length≤57*(span x)^2*r := by
  rw [length]
  let n := span x
  have u : 1≤n := Nat.succ_pos _
  have t : n≤n^2 := by nlinarith
  have y : (raw x).encode.length≤n := Nat.le_succ _
  have a := Nat.mul_le_mul_right r t
  have b := Nat.mul_le_mul_right r u
  have c := Nat.mul_le_mul_left n h
  change r≤12+3*((3*n^2+11*n)*r+(raw x).encode.length) ∧
    12+3*((3*n^2+11*n)*r+(raw x).encode.length)≤57*n^2*r
  constructor <;> nlinarith

def times (k C L : ℕ) (x : Bits) :=
  (2^(k+1)*C)*(57*(span x)^2)^k + L + 1
theorem budget (k C L : ℕ) : UnaryFn (times k C L) :=
  (((UnaryFn.const (2^(k+1)*C)).mul
    (((UnaryFn.const 57).mul (span_fp.pow_const 2)).pow_const k)).add (UnaryFn.const L)).add
    (UnaryFn.const 1)
theorem big (k C L : ℕ) (x : Bits) : L≤(packet (times k C L x) x).length := by
  have a : L<times k C L x := by unfold times;omega
  exact a.le.trans (bounds _ (Nat.zero_lt_of_lt a)).1

theorem majority {C L : ℕ}
    (e : m^(k+1)≤C*(packet (times k C L x) x).length^k) : 2*m<times k C L x := by
  let r := times k C L x
  let d := 57*(span x)^2
  have p : 0<r := Nat.succ_pos _
  have y : (2^(k+1)*C)*d^k<r := by unfold r times d;omega
  have h := Nat.pow_le_pow_left (bounds x p).2 k
  have t : (2*m)^(k+1)<r^(k+1) := by
    calc
      _ = 2^(k+1)*m^(k+1) := mul_pow _ _ _
      _ ≤ 2^(k+1)*(C*((packet r x).length^k)) := Nat.mul_le_mul_left _ e
      _ ≤ 2^(k+1)*(C*((d*r)^k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = ((2^(k+1)*C)*d^k)*r^k := by rw [mul_pow];ring
      _ < r*r^k := Nat.mul_lt_mul_of_pos_right y (pow_pos p _)
      _ = _ := (pow_succ' r k).symm
  exact lt_of_not_ge (fun u => (not_le.mpr t) (Nat.pow_le_pow_left u _))

end
end KnotRoundTrip.Next.Shore.Apex.Single.Repeat
