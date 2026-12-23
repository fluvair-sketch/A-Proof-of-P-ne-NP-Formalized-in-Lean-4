import QuantAssemble

/-! Price comparison in the ORIGINAL unary serialization. There is
no common projection here and each local predicate can be a circuit
with arbitrary internal sharing. A fixed-machine multiplicative factor
and a quadratic spelling term suffice. -/
namespace CoastlineQ.Quant.Raw
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width)
open scoped Classical
noncomputable section

def whole (P : Packet) (b : ℕ) :=
  ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.encode.length≤b ∧
    ∀ r∈rows P, Native.clears P.D P.w P.d P.cfg P.state C r
def parts (P : Packet) (b : ℕ) := ∀ i∈Stop.exits P.D.toTM, fits P i b
def factor (k : ℕ) := 8*(k+13)^2

variable {P : Packet} {L b n k : ℕ}

theorem compare_aux (w k b t : ℕ) (h : t*t≤2*b) :
    Table.price (width w) (k*(t+1)+64*(w+1)+5) ≤ factor k*(b+(width w)^2) := by
  let W := width w
  let m := k*(t+1)+64*(w+1)+5
  have top : Table.price W m≤2*(W+m+2)^2 := by unfold Table.price;nlinarith
  have lin : W+m+2≤(k+13)*(t+W) := by
    have big : k≤k*W := Nat.le_mul_of_pos_right k (by unfold W width;omega)
    unfold m
    have u : 64*(w+1)+7≤12*W := by unfold W width;omega
    nlinarith
  have quad : (t+W)^2≤4*(b+W^2) := by
    rcases le_total t W with a|a
    · nlinarith [Nat.mul_le_mul a a,Nat.mul_le_mul_left W a]
    · have twice : 2*(t*W)≤t*t+W*W := by
        obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le a
        rw [e]
        nlinarith
      nlinarith
  calc
    Table.price W m ≤ 2*(W+m+2)^2 := top
    _ ≤ 2*((k+13)*(t+W))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lin _)
    _ = 2*(k+13)^2*(t+W)^2 := by ring
    _ ≤ 2*(k+13)^2*(4*(b+W^2)) := Nat.mul_le_mul_left _ quad
    _ = factor k*(b+W^2) := by unfold factor;ring

theorem forward (codec : Stop.Codec P) (h : whole P b) : parts P b := by
  obtain ⟨C,w,l,a⟩ := h
  exact fun i _ => ⟨C,any_exit codec w a i,l⟩

theorem reduce {i : QuantOrigin.Key P.D.toTM} (h : fits P i b) :
    fitsGates P i (Nat.sqrt (2*b)) := by
  obtain ⟨C,⟨w,a⟩,e⟩ := h
  obtain ⟨D,d,l,eq⟩ := Prune.shrink w
  exact ⟨D,⟨d,by rw [equal (P:=P) eq];exact a⟩,Nat.le_sqrt.mpr (l.trans (Nat.mul_le_mul_left _ e))⟩

theorem backward (codec : Stop.Codec P) (start : Stop.safeStart P) (each : parts P b) :
    whole P (factor (Stop.exits P.D.toTM).card * (b+(width P.w)^2)) := by
  obtain ⟨C,w,l,all⟩ := splice (b:=Nat.sqrt (2*b)) codec start (fun i e => reduce (each i e))
  have fee : C.encode.length≤Table.price (width P.w) C.length :=
    RawCircuit.encode_length_le _ _ _ rfl w.2
  exact ⟨C,w,fee.trans ((Table.mono l).trans (compare_aux _ _ b _ (Nat.sqrt_le _))),all⟩

theorem nonempty (h : Native.Negative P.D P.w P.d P.cfg) : ∃ b, whole P b := by
  let S := Native.words (Native.trialBitLength 2 P.w)
  obtain ⟨C,w,_,all⟩ := Native.finite h P.state S (Nat.succ_pos S.card) (Nat.le_succ _)
  exact ⟨_,C,w,le_rfl,fun _ e => all _ ((Native.words_iff _ _).mpr e)⟩

def optimum (P : Packet) (h : Native.Negative P.D P.w P.d P.cfg) := Nat.find (nonempty h)
theorem finite_parts (codec : Stop.Codec P) (h : Native.Negative P.D P.w P.d P.cfg) :
    ∃ b, parts P b := ⟨_,forward codec (Nat.find_spec (nonempty h))⟩
def hardest (P : Packet) (codec : Stop.Codec P) (h : Native.Negative P.D P.w P.d P.cfg) :=
  Nat.find (finite_parts codec h)

theorem prices (codec : Stop.Codec P) (h : Native.Negative P.D P.w P.d P.cfg) :
    hardest P codec h ≤ optimum P h ∧
    optimum P h ≤ factor (Stop.exits P.D.toTM).card*(hardest P codec h+(width P.w)^2) := by
  exact ⟨Nat.find_min' _ (forward codec (Nat.find_spec (nonempty h))),
    Nat.find_min' _ (backward codec (start_safe h) (Nat.find_spec (finite_parts codec h)))⟩

theorem witness (codec : Stop.Codec P) (h : Native.Negative P.D P.w P.d P.cfg)
    (active : (Stop.exits P.D.toTM).Nonempty) :
    ∃ i∈Stop.exits P.D.toTM, ∀ b, fits P i b ↔ hardest P codec h≤b := by
  let m := hardest P codec h
  have hi : parts P m := Nat.find_spec (finite_parts codec h)
  have low : ∃ i∈Stop.exits P.D.toTM, ∀ b, fits P i b → m≤b := by
    by_contra! bad
    obtain ⟨j,hj⟩ := active
    obtain ⟨t,_,l⟩ := bad j hj
    have cheap : parts P (m-1) := by
      intro i e
      obtain ⟨b,⟨C,u,c⟩,gt⟩ := bad i e
      exact ⟨C,u,by omega⟩
    exact absurd (show m≤m-1 from Nat.find_min' (finite_parts codec h) cheap) (by omega)
  obtain ⟨i,e,v⟩ := low
  refine ⟨i,e,fun b => ⟨v b,fun l => ?_⟩⟩
  obtain ⟨C,u,c⟩ := hi _ e
  exact ⟨C,u,c.trans l⟩

end
end CoastlineQ.Quant.Raw
#print axioms CoastlineQ.Quant.Raw.backward
#print axioms CoastlineQ.Quant.Raw.prices
#print axioms CoastlineQ.Quant.Raw.witness
