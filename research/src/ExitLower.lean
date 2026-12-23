import ExitFocus

/-! Translate the original unary invoice into a gate count, allowing
arbitrary fan-out. The question is local feasibility, not how to
find or print the circuit. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

variable {D : TM k} {C : RawCircuit} {b : ℕ}
theorem small (l : 0<n) (u : b*coeff P.D≤n) (clock : P.w=2*n+3)
    (c : Stop.Codec P) (F : Rule P.D.toTM) (v : entry P F) :
    let C := probe P F
    C.WellFormed (Coast.Native.width P.w) ∧ b*C.encode.length≤n^3 ∧
    Stop.inductiveOn P id (Raw.labels (Coast.Native.width P.w) C) ∧
    implements P F (Raw.labels (Coast.Native.width P.w) C) := by
  obtain ⟨a,d,e,f⟩ := affordable clock l c F v
  refine ⟨a,(Nat.mul_le_mul_left b d).trans ?_,e,f⟩
  rw [←Nat.mul_assoc,show n^3=n*n^2 by ring]
  exact Nat.mul_le_mul_right _ u

theorem invoice {w : ℕ} (l : 1≤w) (p : C.WellFormed w) :
    C.encode.length≤10*C.length^2+w^2 := by
  have e := RawCircuit.encode_length_le w _ _ (Eq.refl C.length) p.2
  have non : 1≤C.length := List.length_pos_iff.mpr p.1
  apply e.trans
  have s : 2*(w*C.length)≤w^2+C.length^2 := by
    rcases le_total w C.length with a|a
    · obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le a
      rw [h];nlinarith
    obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le a
    rw [h];nlinarith
  nlinarith [Nat.mul_le_mul_left C.length non]

theorem gates {w : ℕ} (e : w=2*n+3) (u : 27≤n) (s : 450*b≤n)
    (p : C.WellFormed (Coast.Native.width w)) (high : n^3<b*C.encode.length) :
    n^3<20*b*C.length^2 := by
  have l : Coast.Native.width w≤15*n := by unfold Coast.Native.width;omega
  have t : 2*b*(Coast.Native.width w)^2≤n^3 := by
    calc
      _ ≤ 2*b*(15*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
      _ = 450*b*(n*n) := by ring
      _ ≤ n*(n*n) := Nat.mul_le_mul_right _ s
      _ = n^3 := by ring
  have i := invoice (by unfold Coast.Native.width;omega) p
  have q := Nat.mul_le_mul_left (2*b) i
  nlinarith

def legacy (D : TMDesc) := max (Pressure.threshold D) (Pressure.multiplier D * coeff D)
theorem active (h : real D pad) (e : legacy (fixedNativeDesc D)≤(page D pad).length) :
    let P := pack D pad
    let n := (page D pad).length
    ∃ i∈Stop.exits P.D.toTM, i.1=(rule D).hot ∧ (∃ C, Raw.solves P i C) ∧
      ∀ C, Raw.solves P i C → n^3<Pressure.multiplier P.D*C.encode.length := by
  let P := pack D pad
  let n := (page D pad).length
  have clk : P.w=2*n+3 := time_level _ _
  have a : Pressure.threshold P.D≤n := (max_le_iff.mp e).1
  have b : Pressure.multiplier P.D*coeff P.D≤n := (max_le_iff.mp e).2
  have u : 27≤n := (max_le_iff.mp a).1
  obtain ⟨i,m,cost⟩ := Pressure.refute (codec h) (Raw.start_safe (negative h)) clk a (impossible h)
  obtain ⟨C,t⟩ := Raw.finite (codec h) (negative h)
  refine ⟨i,m,?_,⟨C,t i⟩,cost⟩
  by_contra p
  obtain ⟨G,v,l⟩ := low clk (by omega) (codec h) (rule D) (enter D pad) i p
  have g := (Nat.mul_le_mul_left (Pressure.multiplier P.D) l)
  rw [←Nat.mul_assoc] at g
  exact (not_lt.mpr (g.trans ((Nat.mul_le_mul_right _ b).trans_eq
    (show n*n^2=n^3 by ring)))) (cost G v)

end
end KnotRoundTrip.Next.Shore.Verdict
