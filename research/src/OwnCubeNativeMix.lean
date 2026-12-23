import OwnCubeEarliest
import OwnCubeHornPaint
import OwnCubeHornRow
import OwnCubeHornFlowData

/-! The assumption tested here is row preservation, not that an
arbitrary program uses pointwise aggregation. The law is forced by
ONE actual KEEP at time zero, tested only on well-formed circuits
of at most five gates. The aggregate need not itself have any size
bound. -/
namespace CoastlineQ.Own.Cube.Mix
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant
open Pinned (GoodAt)
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {ι : Type} {j i n : ℕ} {P : Packet}
    {A : TM j} {f : (ι → Bool) → Bool}

def Small (P : Packet) (n : ℕ) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ C.length≤5 ∧ C.encode.length≤n^3

def pointwise (P : Packet) (f : (ι → Bool) → Bool) (C : ι → RawCircuit) :=
  Decisive.combine P f (fun i => inv P (C i))

/-- Passing this gate on each individual candidate entails passing
it on their pointwise image. All other checks may fail. -/
def Preserves (P : Packet) (n : ℕ) (w : Bits) (f : (ι → Bool) → Bool) :=
  ∀ C : ι → RawCircuit,
    (∀ i, Small P n (C i)) → (∀ i, GoodAt P (inv P (C i)) w) →
      GoodAt P (pointwise P f C) w

theorem lift (P : Packet) (clk : P.w=2*n+3) (big : 13≤n) {x y z : Bits}
    (len : x.length=width P.w ∧ y.length=width P.w ∧ z.length=width P.w)
    (diff : x≠y ∧ x≠z ∧ y≠z) (a b c : ι → Bool) :
    ∃ C : ι → RawCircuit, (∀ i, Small P n (C i)) ∧
      (∀ i, Binary.observe (C i) x=a i) ∧ (∀ i, Binary.observe (C i) y=b i) ∧
      ∀ i, Binary.observe (C i) z=c i := by
  choose C h using fun j => HornPaint.paint_five P clk big len.1 len.2.1 len.2.2
    diff.1 diff.2.1 diff.2.2 (a j) (b j) (c j)
  exact ⟨C,fun j => ⟨(h j).1,(h j).2.1,(h j).2.2.1⟩,fun j => (h j).2.2.2.1,
    fun j => (h j).2.2.2.2.1,fun j => (h j).2.2.2.2.2⟩

theorem actual (g : HornRow.Gate (Select.packet A i))
    (big : 13≤(Shore.page A i).length) :
    Preserves (Select.packet A i) (Shore.page A i).length g.word f ↔ Decisive.Law f := by
  let P := Select.packet A i
  constructor
  · intro h a b c old new
    obtain ⟨C,paid,u,v,w⟩ := lift P (Shore.time_level A i) big g.sizes g.distinct a b c
    have passed (k) : GoodAt P (inv P (C k)) g.word := by
      apply (g.iff_pass _).mpr
      change Binary.observe (C k) g.key1=true ∧ Binary.observe (C k) g.key2=true →
        Binary.observe (C k) g.key3=true
      rw [u k,v k,w k]
      exact old k
    have test := (g.iff_pass _).mp (h C paid passed)
    change (f (fun k => Binary.observe (C k) g.key1)=true ∧
      f (fun k => Binary.observe (C k) g.key2)=true →
      f (fun k => Binary.observe (C k) g.key3)=true) at test
    rw [funext u,funext v,funext w] at test
    exact test new
  intro law C _ pass
  apply (g.iff_pass _).mpr
  exact law (fun k => g.eval1 (inv P (C k))) (fun k => g.eval2 (inv P (C k)))
    (fun k => g.next (inv P (C k))) (fun k => (g.iff_pass _).mp (pass k))

theorem alternative [Fintype ι] {clock : ι → ℕ} {line : ι → Bits} {code : ι → RawCircuit}
    {T : Finset Bits} (core : Core (Shore.page A i) T) (big : 13≤(Shore.page A i).length)
    (reach : ∀ k, Bare.RealAt A i (clock k) (line k))
    (faults : ∀ k, Fault (Shore.page A i) (code k).encode (line k)) :
    ∃ g : HornRow.Gate (Select.packet A i), ∀ f : (ι → Bool) → Bool,
      (∃ r∈T, ¬GoodAt (Select.packet A i) (pointwise (Select.packet A i) f code) r) ∨
      ∃ C : ι → RawCircuit, (∀ k, Small (Select.packet A i) (Shore.page A i).length (C k)) ∧
        (∀ k, demand (Shore.page A i) (C k).encode g.word) ∧
        ¬GoodAt (Select.packet A i) (pointwise (Select.packet A i) f C) g.word := by
  obtain ⟨g⟩ := HornRow.make A i
  refine ⟨g,fun f => ?_⟩
  by_cases legal : Preserves (Select.packet A i) (Shore.page A i).length g.word f
  · have room : 7≤(Shore.page A i).length^3 := (show 7≤13^3 by decide).trans
      (Nat.pow_le_pow_left big _)
    have no := Chrono.no_patch core room ((actual g big).mp legal) reach faults
    left
    by_contra! pass
    exact no pass
  unfold Preserves at legal
  push Not at legal
  obtain ⟨C,small,ok,bad⟩ := legal
  exact .inr ⟨C,small,fun k => (Block.worker A i _ _).mpr (ok k),bad⟩

end
end CoastlineQ.Own.Cube.Mix
#print axioms CoastlineQ.Own.Cube.Mix.actual
#print axioms CoastlineQ.Own.Cube.Mix.alternative
