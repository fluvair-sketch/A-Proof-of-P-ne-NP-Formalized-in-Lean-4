import ExitLower
import QuantLast

/-! Every sufficiently large correct original self packet has a
hard fresh-write subproblem, with a specific control state. No
advice-length bound is placed on the algorithm proposing a circuit. -/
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
def cutoff (D : TMDesc) :=
  max (Side.threshold D) (max (Side.multiplier D*coeff D) (450*Side.multiplier D))

theorem main (h : real D pad) (e : cutoff (fixedNativeDesc D)≤(page D pad).length) :
    let P := pack D pad
    let n := (page D pad).length
    ∃ i∈Stop.exits P.D.toTM, i.1=(rule D).hot ∧ Side.overwrite P.D.toTM i ∧
      Side.expensive P n i true ∧
      ∀ C, Side.localOK P i true C → n^3<20*Side.multiplier P.D*C.length^2 := by
  let P := pack D pad
  let n := (page D pad).length
  have clk : P.w=2*n+3 := time_level _ _
  have a : Side.threshold P.D≤n := (max_le_iff.mp e).1
  have b : Side.multiplier P.D*coeff P.D≤n := (max_le_iff.mp (max_le_iff.mp e).2).1
  have cap : 450*Side.multiplier P.D≤n := (max_le_iff.mp (max_le_iff.mp e).2).2
  have u : 27≤n := (max_le_iff.mp a).1
  have neg := negative h
  have c := codec h
  have miss := mt (Side.enough c (Raw.start_safe neg) clk a) (impossible h)
  push Not at miss
  obtain ⟨i,m,s,charge⟩ := miss
  obtain ⟨C,t⟩ := Raw.finite c neg
  have high : Side.expensive P n i s := ⟨⟨C,Side.from_raw (t i) s⟩,charge⟩
  obtain ⟨w,price,ind,cert⟩ := small (by omega) b clk c (rule D) (enter D pad)
  obtain ⟨_,_,_,_,_,_,_,event,key,side,old,bad⟩ := Side.exposed high price w ind
  obtain ⟨atOne,hot,letter⟩ := fires cert c event old bad
  have fresh : s=true := side.symm.trans (decide_eq_true atOne)
  rw [fresh] at high
  refine ⟨i,m,(congrArg Prod.fst key).symm.trans hot,?_,high,
    fun _ l => gates clk u cap l.1 (high.2 _ l)⟩
  rw [←key]
  exact letter

def concrete (D : TM k) (i : Key (fixedNativeDesc D).toTM) (pad : ℕ) :=
  let P := pack D pad
  let n := (page D pad).length
  real D pad ∧ page D pad∉Q ∧ ¬Binary.works P n ∧
    Side.expensive P n i true ∧
    ∀ C, Side.localOK P i true C → n^3<20*Side.multiplier P.D*C.length^2

theorem recurrent {U : ℕ → ℕ} {a : ℕ} (d : D.DecidesInTime Q U) (t : BigO U (·^a)) :
    ∃ i∈Stop.exits (fixedNativeDesc D).toTM, i.1=(rule D).hot ∧
    Side.overwrite (fixedNativeDesc D).toTM i ∧
    ∀ n, ∃ pad, n≤(page D pad).length ∧ concrete D i pad := by
  let X := fixedNativeDesc D
  let s := Stop.exits X.toTM
  let actors := s.filter fun i => i.1=(rule D).hot ∧ Side.overwrite X.toTM i
  have localCap : Scale.frequent (fun pad => (page D pad).length)
      (fun pad => ∃ i∈actors, concrete D i pad) := by
    intro n
    obtain ⟨pad,h,l⟩ := reaches d t (max n (cutoff X))
    obtain ⟨u,v⟩ := max_le_iff.mp l
    obtain ⟨i,g,w,z,c,p⟩ := main h v
    exact ⟨pad,u,i,Finset.mem_filter.mpr ⟨g,w,z⟩,h,no h,impossible h,c,p⟩
  obtain ⟨i,m,v⟩ := Scale.pin _ actors (fun pad i => concrete D i pad) localCap
  obtain ⟨p,y,z⟩ := Finset.mem_filter.mp m
  exact ⟨i,p,y,z,v⟩

end
end KnotRoundTrip.Next.Shore.Verdict
