import StretchCharge

/-! The original time word is unchanged. A super-polynomial horizon
can now be covered by a paid guard. Each possible competitor still
uses the same native code format and the very same two slots. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open Complexity.CircuitCode
open Coast.Native (Bits Negative within)
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant
open Verdict (pack rule cutoff probe)
variable {D : TM k} {P : Packet} {pad L : ℕ} {i : Key P.D.toTM} {C : RawCircuit}

def floorCost (X : TMDesc) (n : ℕ) := (6200*n)^2*Delay.factor X
theorem allowance_gate (e : floorCost P.D n≤L) :
    6200*n*L≤Delay.purse P.D L := by
  rw [Delay.purse,Nat.le_sqrt',Nat.le_div_iff_mul_le (Delay.pos _).1]
  calc
    _ = floorCost P.D n*L^2 := by unfold floorCost;ring
    _ ≤ L*L^2 := Nat.mul_le_mul_right _ e
    _ = L^3 := by ring

theorem interval (clk : P.w=2*n+3) (p : 0<n) (u : n≤L) (e : floorCost P.D n≤L) :
    Coast.Native.width P.w+3≤Delay.purse P.D L ∧
    512*(min L P.d+1)*(P.w+1)≤Delay.purse P.D L := by
  have z := allowance_gate (P:=P) e
  constructor
  · have a : 6200*n≤6200*n*L := Nat.le_mul_of_pos_right _ (by omega)
    unfold Coast.Native.width;omega
  exact le_trans (b:=512*(2*L)*(6*n)) (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega)) (by omega)) (le_trans (by nlinarith) z)

theorem late (cr : Stop.Codec P) (neg : Negative P.D P.w P.d P.cfg)
    (clk : P.w=2*n+3) (p : 0<n) (u : n≤L) (e : floorCost P.D n≤L)
    (v : focused P L i) (cheap : Verdict.spare P L C) :
    Verdict.Counterpair P i C L := by
  obtain ⟨base,ok⟩ := interval clk p u e
  obtain ⟨E,a,g,_⟩ := Early.bounded P neg (min L P.d) (min_le_right _ _)
  obtain ⟨z,y,j,m,l,f,o,h,b⟩ := Delay.delay cr v.1 a (g.trans ok) base cheap.1 cheap.2.1 cheap.2.2
  obtain ⟨d,r⟩ := Verdict.impossible_pair neg f
  exact ⟨z,y,j,m,l,f,congrArg Prod.fst f.2.2.2.2.1,((Canonical.test f).1 rfl).1,o,d,r,h,b⟩

theorem gate_cap (clk : P.w=2*n+3) (p : 0<n) (u : n≤L) (e : floorCost P.D n≤L)
    (v : C.WellFormed (Coast.Native.width P.w))
    (t : Stop.inductiveOn P id (Raw.labels (Coast.Native.width P.w) C)) (l : C.length≤L) :
    Verdict.spare P L C := by
  have b : Coast.Native.width P.w≤41*L := by unfold Coast.Native.width;omega
  have a := Verdict.invoice (by unfold Coast.Native.width;omega) v
  have q : C.encode.length≤1700*L^2 :=
    a.trans (by nlinarith [Nat.pow_le_pow_left l 2,Nat.pow_le_pow_left b 2])
  have k : 3400*Delay.factor P.D≤L := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) e
    nlinarith
  refine ⟨v,t,(Nat.mul_le_mul_left _ q).trans ?_⟩
  rw [show 2*Delay.factor P.D*(1700*L^2)=(3400*Delay.factor P.D)*L^2 by ring,
    show L^3=L*L^2 by ring]
  exact Nat.mul_le_mul_right _ k

end
end KnotRoundTrip.Next.Shore.Stretch
