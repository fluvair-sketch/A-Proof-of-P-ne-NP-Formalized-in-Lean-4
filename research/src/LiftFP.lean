import LiftData

/-! Uniform construction of the length-adjusted instance. No SAT witness
or parse of the source is needed to compute the output. The exact radius
identity uses the even length of a canonical CNF encoding. -/
namespace BarrierRoundTrip.Lift
open Complexity Complexity.SAT

theorem target_power_bound (l : ℕ) : 2 ^ Nat.size (target l) ≤ 2 * target l := by
  have pos : 0 < Nat.size (target l) := Nat.size_pos.mpr (by unfold target; omega)
  have prev : 2 ^ (Nat.size (target l) - 1) ≤ target l :=
    Nat.lt_size.mp (by omega)
  calc
    2 ^ Nat.size (target l) = 2 ^ (Nat.size (target l) - 1 + 1) := by
      rw [Nat.sub_add_cancel pos]
    _ ≤ 2 * target l := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 prev

theorem padIndex_bound (l : ℕ) : padIndex l ≤ target l := by
  have h := target_power_bound l
  unfold padIndex
  omega

theorem padIndex_unary : UnaryFn (fun x => padIndex x.length) := by
  have len : UnaryFn (fun x => x.length) := UnaryFn.length id_mem_FP
  have t : UnaryFn (fun x => target x.length) :=
    ((UnaryFn.const 45).mul (len.div (UnaryFn.const 2))).add (UnaryFn.const 93)
  have power := (UnaryFn.const 2).pow_of_le t.size ((UnaryFn.const 2).mul t)
    (fun x => target_power_bound x.length)
  exact power.sub t

private theorem literal_fp (sign : Bool) {v : W → ℕ} (u : UnaryFn v)
    {c : W → Clause} (rest : (fun x => Clause.encode (c x)) ∈ FP) :
    (fun x => Clause.encode (⟨sign,v x⟩ :: c x)) ∈ FP := by
  have run := ((UnaryFn.const 2).mul u).mem_FP
  have body := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [sign,sign]) run)
    (constFn_mem_FP [false,true])
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP body rest) ?_
  intro x
  exact (Clause.encode_cons' ⟨sign,v x⟩ (c x)).symm

private theorem unit_fp {v : W → ℕ} (u : UnaryFn v) :
    (fun x => Clause.encode (unitClause (v x))) ∈ FP := by
  have nilC : (fun _ : W => Clause.encode []) ∈ FP := constFn_mem_FP _
  exact literal_fp true u (literal_fp true u (literal_fp true u nilC))

private theorem clause_fp {c : W → Clause} {t : W → CNF}
    (first : (fun x => Clause.encode (c x)) ∈ FP)
    (rest : (fun x => CNF.encode (t x)) ∈ FP) :
    (fun x => CNF.encode (c x :: t x)) ∈ FP :=
  Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP first (constFn_mem_FP [true,false])) rest

theorem extra_fp : (fun x : W => (extra x.length).encode) ∈ FP := by
  have len : UnaryFn (fun x => x.length) := UnaryFn.length id_mem_FP
  have u : UnaryFn (fun x => offset x.length) :=
    ((UnaryFn.const 2).mul len).add (UnaryFn.const 2)
  have nilC : (fun _ : W => Clause.encode []) ∈ FP := constFn_mem_FP _
  have nilF : (fun _ : W => CNF.encode []) ∈ FP := constFn_mem_FP _
  have tail := literal_fp true (UnaryFn.const 0)
    (literal_fp false (UnaryFn.const 0) (literal_fp true padIndex_unary nilC))
  exact clause_fp (unit_fp u)
    (clause_fp (unit_fp (u.add (UnaryFn.const 2)))
      (clause_fp (unit_fp (u.add (UnaryFn.const 6))) (clause_fp tail nilF)))

theorem append_fp : appendCode ∈ Complexity.FP :=
  Cobham.appendFn_mem_FP id_mem_FP extra_fp

theorem packed_fp : packedCode ∈ Complexity.FP :=
  mem_FP_pair append_fp (constFn_mem_FP [])

private theorem clause_even (c : Clause) : c.encode.length % 2 = 0 := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [Clause.encode_cons,List.length_append,List.length_append,doubleBits_length]
    have two : [false,true].length = 2 := rfl
    omega

theorem encode_even (φ : CNF) : φ.encode.length % 2 = 0 := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [CNF.encode_cons,List.length_append,List.length_append]
    have even := clause_even c
    have two : [true,false].length = 2 := rfl
    omega

theorem extra_length (l : ℕ) :
    (extra l).encode.length = 18 * offset l + 104 + 2 * padIndex l := by
  simp only [extra,unitClause,CNF.length_encode,List.foldr_cons,List.foldr_nil,
    Clause.length_encode,Lit.encodeRaw_length]
  omega

theorem append_length (x : W) :
    (appendCode x).length = 37 * x.length + 140 + 2 * padIndex x.length := by
  rw [appendCode,List.length_append,extra_length,offset]
  omega

/-- Linear output length on all inputs, even the malformed ones. -/
theorem packed_linear (x : W) : (packedCode x).length ≤ 164 * x.length + 654 := by
  rw [packedCode,pair_length,append_length,List.length_nil]
  have h := padIndex_bound x.length
  unfold target at h
  omega

theorem length_power (φ : Complexity.SAT.CNF) :
    4*(padded φ).encode.length+24+16*(offset φ.encode.length + 8) =
      2^(Nat.size (target φ.encode.length)+3) := by
  rw [encode_padded,append_length,pow_add,show (2:ℕ)^3=8 by decide]
  have even := encode_even φ
  have room := Nat.lt_size_self (target φ.encode.length)
  have t : 2 * target φ.encode.length = 45 * φ.encode.length + 186 := by
    unfold target
    omega
  unfold offset padIndex
  omega

end BarrierRoundTrip.Lift

#print axioms BarrierRoundTrip.Lift.packed_fp
#print axioms BarrierRoundTrip.Lift.packed_linear
#print axioms BarrierRoundTrip.Lift.length_power
