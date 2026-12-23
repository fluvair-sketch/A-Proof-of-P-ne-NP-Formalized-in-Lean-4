import OwnBareVerify
import OwnPortMain

/-! An unconditional positive comparison. Every sufficiently long
page in one public prefix block is in the original Q, yet it has the
same-sized one-bit test matrix and sharp context tradeoff. The source
of these pages does not decide Q and is not qualified. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open PNP.Replay (Slot)
open Port (Board)
open scoped Classical
noncomputable section

variable {j E pad K J : ℕ} {A : TM j}

structure Center (A : TM j) (pad : ℕ) (b : Board E) : Prop where
  page : b.page=Shore.page A pad
  inQ : b.page∈Shore.Q
  yes : ∃ B : RawCircuit, original A pad B ∧ B.encode=b.base ∧ Valid b.page B.encode
  real : ∃ t : Slot E → ℕ, Function.Injective t ∧
    ∀ i, Slice.Decoded (Select.packet A pad) (t i) (b.row i)

theorem center (h : Positive A pad K) (pos : 0<K)
    (wide : K*2^E≤(Shore.page A pad).length^3) :
    ∃ b : Board E, Center A pad b := by
  obtain ⟨yes,D,B,s,G,r,price,_,data,valid,_⟩ := h
  have big : 2^E≤D.card := Nat.le_of_mul_le_mul_left (wide.trans price) pos
  let a : Slot E → ℕ := fun i => (D.equivFin.symm (Fin.castLE big i)).val
  have mem (i : Slot E) : a i∈D := (D.equivFin.symm (Fin.castLE big i)).property
  have inj : Function.Injective a := by
    intro i k e
    have q := D.equivFin.symm.injective (Subtype.ext e :
      D.equivFin.symm (Fin.castLE big i)=D.equivFin.symm (Fin.castLE big k))
    exact Fin.ext (congrArg (@Fin.val D.card) q)
  let b : Board E := {
    page := Shore.page A pad
    valid := NativeSafety.uniformCompactDomain_own A pad
    codes := fun i => G (a i)
    base := B.encode
    site := fun i => s (a i)
    row := fun i => r (a i)
    short := fun i => (data.one _ (mem i)).1.2
    formed := fun i => by
      rw [←Shore.time_level]
      exact (data.one _ (mem i)).1.1
    single := fun i => (data.one _ (mem i)).2.1
    sites := fun i k eq => inj (data.family.inj (mem i) (mem k) eq)
    distinct := fun i k eq => inj (data.rows (mem i) (mem k) eq)
    width := fun i => (data.one _ (mem i)).2.2.1
    exactRow := fun i => (data.one _ (mem i)).2.2.2.1 }
  exact ⟨b,rfl,yes,⟨B,data.formed,rfl,valid⟩,a,inj,fun i => (data.one _ (mem i)).2.2.2.2⟩

theorem unqualified (pad : ℕ) (yes : Shore.page A pad∈Shore.Q) :
    ¬Shore.real A pad := fun r => Shore.no r yes

def Pages (J : ℕ) :=
  ∀ n : ℕ, let N := J*2^n;
           (Cylinder.block loop N).card*2^Cylinder.overhead loop=2^N ∧
           ∀ p∈Cylinder.block loop N, p.length=N ∧ p∈Shore.Q ∧
             ∃ (d : ℕ) (b : Board (3*n)), p=b.page ∧ Center loop d b

set_option maxHeartbeats 700000 in
theorem pages : ∃ J, 0<J ∧ Pages J := by
  obtain ⟨K,H,c,select⟩ := example_loop
  obtain ⟨L,large⟩ := Cylinder.each loop 0
  let J := max K (max H L)
  have high : K≤J := le_max_left ..
  refine ⟨J,c.trans_le high,fun n => ?_⟩
  let N := J*2^n
  have big : max H L≤N := (le_max_right ..).trans (Nat.le_mul_of_pos_right J (Nat.two_pow_pos _))
  obtain ⟨h,l⟩ := max_le_iff.mp big
  obtain ⟨m,make⟩ := large N l
  obtain ⟨sub,_,density⟩ := Cylinder.fraction loop N m
  refine ⟨density.trans (Cylinder.card _),fun p u => ?_⟩
  have len := (Coast.Native.words_iff _ _).mp (sub u)
  obtain ⟨d,_,rfl⟩ := make _ u
  have yes := select _ (h.trans_eq len.symm)
  have cap : K*2^(3*n)≤(Shore.page loop d).length^3 := by
    rw [len];exact Port.scale c high
  obtain ⟨b,ok⟩ := center yes c cap
  exact ⟨len,yes.1,d,b,ok.page.symm,ok⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.center
#print axioms CoastlineQ.Own.Bare.pages
