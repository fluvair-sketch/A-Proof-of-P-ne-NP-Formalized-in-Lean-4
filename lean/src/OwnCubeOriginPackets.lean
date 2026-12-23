import OwnCubeOriginReturn

/-! A fixed number of N³-length words cannot carry the future
answers. Quantify the message budget separately from the choice
made after the index. The two-row input itself has length Θ(N⁷). -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Bundle (stride pad padded)
open Pairs (Input)
variable {p : Bits} {n b K : ℕ} {P : Pairs p n} {T : Finset Bits}
    {H : Bits → Bits}

theorem messages {Y : Type} [Fintype Y] (core : Core p T) (view : Input n → Y)
    (can : P.Can T view) : 2^n≤Fintype.card Y := by
  have high := Fintype.card_le_of_injective view ((P.only_index core view).mp can)
  simpa only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using high

theorem words_cost (core : Core p T) (view : Input n → Fin b → Bits)
    (fee : ∀ x i, (view x i).length≤p.length^3) (can : P.Can T view) :
    n≤stride p*b := by
  let signal : Input n → Fin b → Fin (stride p) → Bool := fun x i =>
    Feedback.Native.take (stride p) (pad p (view x i))
  have read (x i) : pairFst (Feedback.Native.word (signal x i))=view x i := by
    rw [show Feedback.Native.word (signal x i)=pad p (view x i) from
      Feedback.Native.raw (padded (fee x i)),pad,pairFst_pair]
  have one : Function.Injective signal := by
    intro x y same
    apply (P.only_index core view).mp can
    funext i
    rw [←read x i,same,read]
  have bound := messages (P:=P) core signal ((P.only_index core _).mpr one)
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_bool,←pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound

theorem cubic_words (core : Core p T) (rates : Rates p K n) (pos : 0<p.length)
    (view : Input n → Fin b → Bits) (fee : ∀ x i, (view x i).length≤p.length^3)
    (can : P.Can T view) : p.length^3≤20*K*b := by
  have up : stride p ≤ 4*p.length^3 := by
    have q : 0<p.length^3 := by positivity
    unfold stride
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<p.length^3 by positivity)
  calc
    p.length^3*p.length^3=p.length^6 := by ring
    _ ≤ 5*K*n := rates.cost
    _ ≤ 5*K*(4*p.length^3*b) := Nat.mul_le_mul_left _
      ((words_cost core view fee can).trans (Nat.mul_le_mul_right _ up))
    _ = p.length^3*(20*K*b) := by ring

theorem no_short_view (core : Core p T) (rates : Rates p K n) {view : Input n → Bits}
    (fee : ∀ x, (view x).length≤p.length^3) : ¬P.Can T view :=
  fun can => Pairs.bounded fee (rates.fee.trans_le (Nat.div_le_self ..))
    ((P.only_index core view).mp can)

theorem no_short_query (valid : p∈Shore.dom) (core : Core p T) (rates : Rates p K n)
    (gives : Query.Gives H) {view : Input n → Bits} (fee : ∀ x, (view x).length≤p.length^3) :
    ¬∃ f : Bits → Fin n → Bits, ∀ x i, f (view x) i=Query.result P x i H :=
  fun ok => Pairs.bounded fee (rates.fee.trans_le (Nat.div_le_self ..))
    ((Query.exact_signal P valid core gives view).mp ok)

theorem question_size (valid : p∈Shore.dom) (pos : 0<p.length) (rates : Rates p K n)
    (x : Input n) (i : Fin n) :
    let m := (Query.ask P x i).length
    p.length^7≤5*K*m ∧ m≤153*p.length^7 := by
  dsimp only
  rw [Query.length]
  let N := p.length
  have low : N≤Shore.width p+2 := by rw [Crossing.dim valid,trialBitLength];unfold N;omega
  have high : Shore.width p+2≤49*N := by rw [Crossing.dim valid,trialBitLength];unfold N;omega
  have plus : N≤N^7 := Nat.le_self_pow (by decide) N
  have hi : n+2≤3*N^6 := by have q : n≤N^6 := rates.cap;have := rates.many;omega
  constructor
  · calc
      N^7=N*N^6 := by ring
      _≤N*(5*K*n) := Nat.mul_le_mul_left _ rates.cost
      _=5*K*(N*n) := by ring
      _≤_ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul low (show n≤n+2 by omega)).trans
        (Nat.le_add_left _ _))
  have q := (Nat.mul_le_mul high hi).trans_eq (show 49*N*(3*N^6)=147*N^7 by ring)
  change 2*N+4+_≤153*N^7
  change 0<N at pos
  omega

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.words_cost
#print axioms CoastlineQ.Own.Cube.OriginCut.cubic_words
#print axioms CoastlineQ.Own.Cube.OriginCut.no_short_query
#print axioms CoastlineQ.Own.Cube.OriginCut.question_size
