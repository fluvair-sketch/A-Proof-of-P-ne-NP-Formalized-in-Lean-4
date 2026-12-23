import OwnNeedlePanel
import OwnSliceBank

/-! The gate count and the full code length do not depend on the
selected clock cut. All cuts have one bit changed from the same
baseline, using exactly the original circuit encoding. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits NativeFits)
open Quant
open Slice.Bank
open scoped Classical
noncomputable section

def Flip (y z : Bits) (i : ℕ) :=
  y.length=z.length ∧ y[i]?=some false ∧ z[i]?=some true ∧
    ∀ k : ℕ, k≠i → y[k]?=z[k]?

def Reads (P : Packet) (C G : RawCircuit) (T : ℕ) :=
  ∀ t m a v, NativeFits P.w t m a →
    (inv P G t m a v=true ↔
      inv P C t m a v=true ∧ t≤T ∧ ¬(t=T ∧ a=Slice.heads m))

variable {P : Packet} {D C E : RawCircuit} {b T s : ℕ}

private theorem wire (g : Ready P b C D) (T : ℕ) :
    ∃ i, i < Native.width P.w+D.length ∧
      ∀ x, NativeJoin.stores D ((Bus.panel P.D P.w).bits x) i
        (decide (lower P b (T%2^b) x)) :=
  g.low _ (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem charged {w b n k : ℕ} (size : D.length≤n+12*(w+2^b+1))
    (avail : Native.width w+D.length=s)
    (small : k<2^b) (fee : E.length≤4*(2^b+1)) (i : ℕ) :
    (write D s (2^b) k i++E).length≤2*n+40*(w+2^b+1) := by
  have l := width avail small i
  rw [List.length_append]
  unfold Native.width at l avail
  omega

theorem compile (P : Packet) (H b : ℕ) (l : b≤P.w) (clock : H<2^(b+b))
    (C : RawCircuit) (wf : C.WellFormed (Native.width P.w)) :
    ∃ z : Bits, ∀ T≤H, ∃ (G : RawCircuit) (i : ℕ),
      G.WellFormed (Native.width P.w) ∧ G.length≤2*C.length+40*(P.w+2^b+1) ∧
      Flip G.encode z i ∧ Reads P C G T := by
  let S := Bus.panel P.D P.w
  obtain ⟨D,g,price⟩ := Slice.Bank.prepare P b l C wf
  let s := Native.width P.w+D.length
  have big : 4≤s := by unfold s Native.width;omega
  obtain ⟨E,ok,fee,agree⟩ := shared P b C D g
  refine ⟨blank (D++reserve s) E s (2^b),fun T small => ?_⟩
  obtain ⟨i,cheap,read⟩ := wire g T
  have topT := small.trans_lt clock
  have up := quotient b topT
  let W := write D s (2^b) (T/2^b) i
  have top : W.TopologicallyWellFormed (Native.width P.w) := valid g.top rfl big cheap _ _
  have good : (W++E).WellFormed (Native.width P.w) :=
    attach top (width (D:=D) (w:=Native.width P.w) (s:=s) rfl up i).symm ok
  have bill : (W++E).length≤2*C.length+40*(P.w+2^b+1) := charged price rfl up fee i
  refine ⟨W++E,place (D++reserve s) E s (2^b) (T/2^b) i,good,bill,
    bits (D++reserve s) E s (2^b) (T/2^b) i big up cheap,?_⟩
  intro t m a v fit
  let x : Bus.Reading P.D P.w := ⟨t,m,a,v,fit⟩
  have pre : D.TopologicallyWellFormed (S.bits x).length := by rw [S.size];exact g.top
  have len : (S.bits x).length+D.length=s := by rw [S.size];rfl
  have y := view pre len big (read x) (2^b) (T/2^b)
  change Binary.observe (W++E) (S.bits x)=true ↔ _
  rw [Binary.observe,show (W++E).eval? (S.bits x)=_ from eval y ok.1]
  exact agree x T topT

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.compile
