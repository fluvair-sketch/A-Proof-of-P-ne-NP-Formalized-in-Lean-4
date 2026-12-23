import CubeSemanticFlip

/-! From the middle packet alone, spell the physical two-head INIT row.
The free fields are set to zero. The arbitrary address version will
also distinguish semantic classes in a query experiment. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own CoastlineQ.Quant Coast.Native
open scoped Classical
noncomputable section
variable {w i k : ℕ} {s u : W} {b : Bool}

def addresses (i k : ℕ) : Addr := Tickets.two (.work i) (.out k)
def frameWord (w i k : ℕ) : W :=
  [false,false] ++ List.replicate (5*w) false ++
    (false :: Nat.toBits w i) ++ (true :: Nat.toBits w k) ++ List.replicate 8 false

theorem frame_size (w i k : ℕ) : (frameWord w i k).length=trialBitLength 2 w := by
  simp only [frameWord,List.length_append,List.length_cons,List.length_nil,
    Nat.length_toBits,List.length_replicate,trialBitLength]
  omega

theorem slot {m : ℕ} (align : s.length=m) (fit : i<2^w) (b : Bool) (u : W) :
    (s ++ (b::Nat.toBits w i) ++ u)[m]?=some b ∧
    readNatField (s ++ (b::Nat.toBits w i) ++ u) (m+1) w=i := by
  subst m
  rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
  refine ⟨rfl,?_⟩
  rw [readNatField,← List.drop_drop,List.drop_left]
  change Nat.fromBits ((Nat.toBits w i ++ u).take w)=i
  rw [List.take_left' (Nat.length_toBits ..),Nat.fromBits_toBits fit]

theorem frame_addr (a : i<2^w) (b : k<2^w) :
    initialAddr (k:=2) w (frameWord w i k)=addresses i k := by
  let s := [false,false] ++ List.replicate (5*w) false
  let u := (true::Nat.toBits w k) ++ List.replicate 8 false
  have size : s.length=2+5*w := by simp [s];omega
  have e : frameWord w i k=s ++ (false::Nat.toBits w i) ++ u := by
    simp only [frameWord,s,u,List.append_assoc]
  have len : (s ++ (false::Nat.toBits w i)).length=2+5*w+(w+1) := by
    rw [List.length_append,size,List.length_cons,Nat.length_toBits]
  have p := slot size a false u
  have q := slot len b true (List.replicate 8 false)
  funext j
  fin_cases j
  · rw [e]
    simp only [initialAddr,Fin.val_zero,Nat.zero_mul,Nat.add_zero,p.1,p.2]
    rfl
  change initialAddr w (s ++ (false::Nat.toBits w i) ++ (true::Nat.toBits w k) ++
    List.replicate 8 false) (1 : Fin 2)=_
  simp only [initialAddr,Fin.val_one,Nat.one_mul,q.1,q.2]
  rfl

theorem decode {Q : Type} (state : ℕ → Option Q) (a : i<2^w) (b : k<2^w) :
    decodeTrialBits (k:=2) w state (frameWord w i k)=some (.initial (addresses i k)) := by
  have tag : readNatField (frameWord w i k) 0 2=0 := rfl
  rw [←frame_addr a b]
  unfold decodeTrialBits
  simp only [frame_size,ne_eq,not_true_eq_false,ite_false,tag]
  rfl

def automatic (p : W) := frameWord (2*p.length+3) ((pairSnd p).length+1) (p.length+1)

theorem automatic_fp : automatic∈FP := by
  have a := UnaryFn.length id_mem_FP
  have w := ((UnaryFn.const 2).mul a).add (UnaryFn.const 3)
  have v := ((UnaryFn.const 5).mul w).replicate_mem_FP false
  have first := PNPBlueprint.FixedAlternation.NativeSafety.fixedNatBits_mem_FP w
    ((UnaryFn.length pairSnd_mem_FP).add (UnaryFn.const 1))
  have second := PNPBlueprint.FixedAlternation.NativeSafety.fixedNatBits_mem_FP w
    (a.add (UnaryFn.const 1))
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP (constFn_mem_FP [false,false]) v)
      (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) first))
      (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) second))
    (constFn_mem_FP (List.replicate 8 false))

theorem actual {j : ℕ} (M : TM j) (pad : ℕ) :
    home M pad (automatic (Shore.page M pad)) := by
  let P := Select.packet M pad
  have d : pairSnd (Shore.page M pad)=Shore.total M pad :=
    pairSnd_pair _ _
  have clk : 2*(Shore.page M pad).length+3=P.w := (Shore.time_level ..).symm
  have a := first_heads (P:=P) (Select.space M pad)
  rw [automatic,d,clk]
  exact decode P.state a.2.2.1 a.2.2.2.1

end
end KnotRoundTrip.Next.Saturation.Head
