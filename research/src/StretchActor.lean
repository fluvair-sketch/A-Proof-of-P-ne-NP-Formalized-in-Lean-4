import StretchLate
import StretchDiagonal

/-! Choose ONE machine before choosing the short input length,
one emitting state and, along an unbounded subsequence, one triple
of read symbols. No polynomial-time claim for this short-input
machine is possible: it is itself covered by the lower bound. -/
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

def sample (P : Packet) (L : ℕ) (C : RawCircuit) :=
  C.WellFormed (Coast.Native.width P.w) ∧
  Stop.inductiveOn P id (Raw.labels (Coast.Native.width P.w) C) ∧ C.length≤L

def stark (D : TM k) (K pad : ℕ) (i : Key (fixedNativeDesc D).toTM) :=
  let P := pack D pad
  let n := (page D pad).length
  let L := extent K n
  real D pad ∧ page D pad∉Q ∧ ¬payable P L ∧ focused P L i ∧
    (∃ C, sample P L C) ∧
    ∀ C, sample P L C → Verdict.Repaired P n i C L

theorem recorded (u : good K D pad)
    (time : 1024≤(page D pad).length)
    (g : floorCost (fixedNativeDesc D) (page D pad).length ≤ extent K (page D pad).length)
    {i : Key (fixedNativeDesc D).toTM}
    (e : focused (pack D pad) (extent K (page D pad).length) i) :
    stark D K pad i := by
  let X := pack D pad
  let n := (page D pad).length
  let L := extent K n
  have pos : 0<n := by unfold n;omega
  have bigger : n≤L := by unfold L extent;omega
  have clk : X.w=2*n+3 := time_level _ _
  have v := original_run u
  have neg : Negative X.D X.w X.d X.cfg := negative v
  refine ⟨v,no v,unpaid u,e,?_,fun C h => ?_⟩
  · obtain ⟨C,w,l,t⟩ := Side.one X
    have le := (show C.length≤C.encode.length from by
      simp only [RawCircuit.encode,NatCode.encode,List.length_append,List.length_replicate,
        List.length_singleton];omega)
    exact ⟨C,w,t,le.trans (l.le.trans (by unfold extent;omega))⟩
  apply Verdict.repair neg time clk
  exact late (Verdict.codec v) neg clk pos bigger g e (gate_cap clk pos bigger g h.1 h.2.1 h.2.2)

theorem all_pads (p : 0<K) (h : light D (target K)) :
    ∃ b, ∀ pad≥b, ∃ i∈Stop.exits (fixedNativeDesc D).toTM,
      i.1=(rule D).hot ∧ Side.overwrite (fixedNativeDesc D).toTM i ∧ stark D K pad i := by
  let X := fixedNativeDesc D
  obtain ⟨l,q⟩ := physical h
  obtain ⟨s,r⟩ := dominates p
    ((((PolyBound.const 6200).mul PolyBound.id).pow 2).mul (PolyBound.const (Delay.factor X)))
  let m := max s (max 1024 (cutoff X))
  refine ⟨max l (2^m),fun pad v => ?_⟩
  obtain ⟨a,d⟩ := max_le_iff.mp v
  obtain ⟨z,b⟩ := max_le_iff.mp (grows D m pad d)
  obtain ⟨t,x⟩ := max_le_iff.mp b
  obtain ⟨i,o,c,j,f⟩ := locate (q pad a) x
  have g : floorCost X (page D pad).length≤extent K (page D pad).length :=
    (r _ z).trans (by unfold extent;omega)
  exact ⟨i,o,c,j,recorded (q pad a) t g f⟩

def control (K : ℕ) (D : TM k) :=
  ∃ i∈Stop.exits (fixedNativeDesc D).toTM, i.1=(rule D).hot ∧
    Side.overwrite (fixedNativeDesc D).toTM i ∧
    ∀ n, ∃ pad, n≤(page D pad).length ∧ stark D K pad i
theorem pinned (p : 0<K) (h : light D (target K)) : control K D := by
  obtain ⟨l,f⟩ := all_pads p h
  let X := fixedNativeDesc D
  let s := (Stop.exits X.toTM).filter
    (fun i => i.1=(rule D).hot ∧ Side.overwrite X.toTM i)
  have general : Scale.frequent (fun pad => (page D pad).length)
      (fun pad => ∃ i∈s, stark D K pad i) := by
    intro n
    obtain ⟨i,u,o,g,t⟩ := f (max l (2^n)) (le_max_left _ _)
    exact ⟨_,grows D n _ (le_max_right _ _),i,Finset.mem_filter.mpr ⟨u,o,g⟩,t⟩
  obtain ⟨i,u,v⟩ := Scale.pin _ s (fun pad i => stark D K pad i) general
  obtain ⟨a,r,e⟩ := Finset.mem_filter.mp u
  exact ⟨i,a,r,e,v⟩

theorem fixed_actor (h : Complexity.P = NP) :
    ∃ K>0, target K∉Complexity.P ∧ ∃ k, ∃ D : TM k, light D (target K) ∧ control K D := by
  obtain ⟨K,p,k,D,q⟩ := installed (readable h)
  exact ⟨K,p,superpolynomial p,k,D,q,pinned p q⟩

end
end KnotRoundTrip.Next.Shore.Stretch
