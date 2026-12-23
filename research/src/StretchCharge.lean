import StretchOwn
import ExitResult

/-! Reuse the original machine, slots and temporal width. The new
number L is a budget parameter only. In particular the reader has
14 n + 27 primary inputs, not 14 L + 27 inputs. -/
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

def payable (P : Packet) (L : ℕ) :=
  ∃ C : RawCircuit, C.encode.length≤L^3 ∧ ∀ r∈rows P,
    Coast.Native.clears P.D P.w P.d P.cfg P.state C r

theorem pay (q : Stop.Codec P) (start : Stop.safeStart P)
    (cap : Coast.Native.width P.w≤15*L) (large : Side.threshold P.D≤L)
    (costs : ∀ j∈Stop.exits P.D.toTM, ∀ s, ∃ C, Side.localOK P j s C ∧
      Side.multiplier P.D*C.encode.length≤L^3) : payable P L := by
  have positive : 0<Side.multiplier P.D := by
    unfold Side.multiplier Side.factor Raw.factor;positivity
  let b := L^3 / Side.multiplier P.D
  have one : ∀ j∈Stop.exits P.D.toTM, ∀ s, Side.affordable P j s b := by
    intro j a s
    obtain ⟨C,t,u⟩ := costs j a s
    exact ⟨C,t,(Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm]; exact u)⟩
  obtain ⟨_,r⟩ := max_le_iff.mp large
  have bound : Side.multiplier P.D*(Coast.Native.width P.w)^2≤L^3 := by
    calc
      _ ≤ Side.multiplier P.D*(15*L)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
      _ = 450*Side.factor P.D*(L*L) := by unfold Side.multiplier;ring
      _ ≤ L*(L*L) := Nat.mul_le_mul_right _ r
      _ = L^3 := by ring
  have l : Side.multiplier P.D*b≤L^3 := Nat.mul_div_le _ _
  obtain ⟨C,_,c,h⟩ := Side.all_parts q start one
  unfold Side.multiplier at l bound
  rw [Nat.mul_assoc] at l bound
  rw [Nat.mul_add] at c
  exact ⟨C,by omega,h⟩

theorem gates (u : Coast.Native.width P.w≤15*L) (l : 450*b≤L)
    (p : C.WellFormed (Coast.Native.width P.w)) (k : L^3<b*C.encode.length) :
    L^3<20*b*C.length^2 := by
  have q := Verdict.invoice (by unfold Coast.Native.width;omega) p
  have a := Nat.mul_le_mul_left (2*b) q
  have t : 2*b*(Coast.Native.width P.w)^2≤L^3 := by
    calc
      _ ≤ 2*b*(15*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
      _ = 450*b*(L*L) := by ring
      _ ≤ L*(L*L) := Nat.mul_le_mul_right _ l
      _ = L^3 := by ring
  nlinarith

def focused (P : Packet) (L : ℕ) (i : Key P.D.toTM) :=
  Side.expensive P L i true ∧
    ∀ C, Side.localOK P i true C → L^3<20*Side.multiplier P.D*C.length^2

theorem stays (cr : Stop.Codec P) (neg : Negative P.D P.w P.d P.cfg)
    (clk : P.w=2*n+3) (v : cutoff P.D≤n) (grow : n≤L)
    (F : Verdict.Rule P.D.toTM) (init : Verdict.entry P F) (no : ¬payable P L) :
    ∃ i∈Stop.exits P.D.toTM, i.1=F.hot ∧ Side.overwrite P.D.toTM i ∧ focused P L i := by
  obtain ⟨a,b⟩ := max_le_iff.mp v
  obtain ⟨p,d⟩ := max_le_iff.mp b
  have u : 27≤n := (max_le_iff.mp a).1
  have cap : Coast.Native.width P.w≤15*L := by unfold Coast.Native.width;omega
  have miss := mt (pay cr (Raw.start_safe neg) cap (a.trans grow)) no
  push Not at miss
  obtain ⟨i,m,s,amount⟩ := miss
  obtain ⟨G,t⟩ := Raw.finite cr neg
  have high : Side.expensive P L i s := ⟨⟨G,Side.from_raw (t i) s⟩,amount⟩
  obtain ⟨w,price,ind,cert⟩ := Verdict.small (by omega) p clk cr F init
  obtain ⟨_,_,_,_,_,_,_,event,key,side,old,bad⟩ :=
    Side.exposed high (price.trans (Nat.pow_le_pow_left grow 3)) w ind
  obtain ⟨atOne,hot,letter⟩ := Verdict.fires cert cr event old bad
  rw [show s=true from side.symm.trans (decide_eq_true atOne)] at high
  refine ⟨i,m,(congrArg Prod.fst key).symm.trans hot,?_,high,fun C l =>
    gates (P:=P) cap (d.trans grow) l.1 (high.2 _ l)⟩
  rw [←key]
  exact letter

theorem locate (h : good K D pad) (big : cutoff (fixedNativeDesc D)≤(page D pad).length) :
    ∃ i∈Stop.exits (fixedNativeDesc D).toTM, i.1=(rule D).hot ∧
      Side.overwrite (fixedNativeDesc D).toTM i ∧
      focused (pack D pad) (extent K (page D pad).length) i := by
  have base := original_run h
  exact stays (P:=pack D pad) (Verdict.codec base) (negative base) (time_level _ _)
    big (by unfold extent;omega) (rule D) (Verdict.enter D pad) (unpaid h)

end
end KnotRoundTrip.Next.Shore.Stretch
