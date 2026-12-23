import EqualCode
import RingBridge
import PositiveInvariant

/-! The public part of a six-slot board is carried verbatim in a
balanced code. Its width depends only on the common root. The code
for a bit is 0100 or 0010. A formula, prefix length and answer
position will be shared, but the complete raw strings need not agree. -/
namespace Elevator
open Complexity LivePairs FixedTests SecondExchange
open BalancedBlock (pack tile)
open scoped Classical
noncomputable section

abbrev W := List Bool
abbrev Id := Slot 5
abbrev Spec := Fin 6 → Bool
def idx : Id ≃ Fin 6 := Fintype.equivOfCardEq (by simp [Id,Slot])
def ask (b : Spec) (i : Id) := b (idx i)
def tape (z : W) := 64*((pairFst z).length+1)
def pad (z : W) := pair z (List.replicate (tape z - (2*z.length+2)) false)
def request (b : Spec) (z : W) := List.ofFn b ++ pad z
def frame (b : Spec) (z : W) := pack (request b z)
def unroll (v : W) :=
  (List.range (v.length/4)).flatMap fun j => [v[4*j+1]?.getD false]

private theorem emit (x : W) :
    (List.range x.length).flatMap (fun j => tile (x[j]?.getD false)) = pack x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change tile b ++ ((List.range x.length).flatMap (fun j => tile (x[j]?.getD false))) = _
    rw [ih];rfl

theorem pack_fp : pack ∈ FP := by
  have h := (FPPred.getBit pairFst_mem_FP UnaryFn.index).ite_mem_FP
    (constFn_mem_FP (tile true)) (constFn_mem_FP (tile false))
  apply mem_FP_of_eq (flatMap_range_mem_FP h (UnaryFn.length id_mem_FP).mem_FP)
  intro w
  simp only [List.length_replicate,pairFst_pair,pairSnd_pair,id_eq]
  rw [← emit]
  apply congrArg (fun f : ℕ → W => (List.range w.length).flatMap f)
  funext i
  cases w[i]?.getD false <;> rfl

theorem unroll_fp : unroll ∈ FP := by
  have i := ((UnaryFn.const 4).mul UnaryFn.index).add (UnaryFn.const 1)
  have size := (UnaryFn.length id_mem_FP).div (UnaryFn.const 4)
  apply mem_FP_of_eq (flatMap_range_mem_FP (getBit_mem_FP pairFst_mem_FP i) size.mem_FP)
  intro w
  simp only [unroll,pairFst_pair,pairSnd_pair,List.length_replicate,id_eq]

theorem decode (x : W) : unroll (pack x)=x := by
  have e (w : W) : unroll (pack w) =
      (List.range w.length).flatMap fun j => [(pack w)[4*j+1]?.getD false] := by
    rw [unroll,BalancedBlock.length,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [e,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have before : pack (b::x)=tile b ++ pack x := rfl
    have here : (pack (b::x))[4*0+1]?.getD false = b := by cases b <;> rfl
    rw [here]
    have after (j : ℕ) :
        (pack (b::x))[4*j.succ+1]? = (pack x)[4*j+1]? := by
      rw [before,List.getElem?_append_right (by cases b <;> simp [tile] <;> omega)]
      rw [show (tile b).length=4 by cases b <;> rfl,show 4*j.succ+1-4=4*j+1 by omega]
    simp only [Function.comp_apply,after,← e x,ih,List.singleton_append]

theorem tape_fp : UnaryFn tape :=
  (UnaryFn.const 64).mul ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1))

theorem pad_fp : pad ∈ FP :=
  mem_FP_pair id_mem_FP ((tape_fp.sub
    (((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 2))).replicate_mem_FP false)

theorem frame_fp (b : Spec) : frame b ∈ FP :=
  mem_FP_comp (Cobham.appendFn_mem_FP (constFn_mem_FP (List.ofFn b)) pad_fp) pack_fp

theorem code_length {n l : ℕ} (q : Pool n) (h : ∀ j, (q j).length=l) :
    (code n q).length=(2*l+2)*n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,pair_length,h,ih _ (fun j => h j.succ),Nat.mul_succ];omega

theorem enough {q : Query} {p : SecondExchange.Board 5} (h : Legal q p) :
    let z := wire (packed q) p
    2*z.length+2 ≤ tape z := by
  obtain ⟨n,le,slots⟩ := h
  simp only [wire,tape,pairFst_pair,pair_length,packed,
    code_length _ (fun j => (slots (some j)).2),(slots none).2]
  omega

theorem request_size {q : Query} {p : SecondExchange.Board 5} (h : Legal q p) (b : Spec) :
    (request b (wire (packed q) p)).length = 6+64*((packed q).length+1) := by
  have le : 2*(wire (packed q) p).length+2 ≤ tape (wire (packed q) p) := enough h
  rw [request,List.length_append,List.length_ofFn,pad,pair_length,List.length_replicate]
  have t : tape (wire (packed q) p)=64*((packed q).length+1) := by
    rw [tape,wire,pairFst_pair]
  omega
end
end Elevator
#print axioms Elevator.frame_fp
#print axioms Elevator.decode
#print axioms Elevator.request_size
