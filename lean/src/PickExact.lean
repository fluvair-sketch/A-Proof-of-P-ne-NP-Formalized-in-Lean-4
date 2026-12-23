import PickFormula

/-! The packet is always in the original Q. Its same candidate
passes all rows exactly when the input formula is unsatisfiable. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

def candidate (x : Bits) := (circuit (stream x) x.length).encode
def fit (n : ℕ) (c : Bits) := c.length≤(page n).length^3
def honest (n : ℕ) (c : Bits) := Coast.Good body Shore.width (page n) c
def point (x : Bits) := pair (page x.length) (candidate x)

theorem admits (n : ℕ) : page n∈Q := by
  have h : ∀ i∈fls.vars, i<arity n := by simp [BoolFormula.vars]
  have l : 2≤arity n := by have := room n;omega
  obtain ⟨_,b,_⟩ := print l h
  refine (original _).mpr ⟨valid_packet _,(write (arity n) fls).encode,b.trans ?_,?_⟩
  · have e := budget_floor n
    obtain ⟨_,v⟩ := Coast.Native.fee (N:=N (desc n)) (by omega)
    rw [arity,(Coast.Native.sizes _).2.2.2.1]
    apply le_trans _ v
    apply Coast.Table.mono
    have s : 32≤Nat.sqrt (N (desc n)) := Nat.le_sqrt.mpr (by omega)
    have := Nat.mul_le_mul_left (N (desc n)) s
    unfold Coast.Native.limit BoolFormula.size;omega
  exact (good (machine n h)).mpr (fun _ _ => by simp [BoolFormula.eval])

theorem send_time (a : Bits) (u : a.length<arity n) :
    ∃ t≤deadline (desc n), reading (arity n) t=a++List.replicate (arity n-1-a.length) false := by
  let y := a++List.replicate (arity n-1-a.length) false
  have l : y.length=arity n-1 := by simp [y];omega
  have b := Nat.fromBits_lt_pow_length y
  rw [l] at b
  refine ⟨Nat.fromBits y,b.le,?_⟩
  have w : (false::y).length=arity n := by rw [List.length_cons,l];omega
  have r := Nat.toBits_fromBits (false::y)
  rw [w,Nat.fromBits,ite_eq_right (by decide : ¬false=true),Nat.zero_mul,Nat.zero_add] at r
  rw [reading,r]
  rfl

theorem handles (h : φ.Is3CNF) :
    let x := φ.encode
    fit x.length (candidate x) ∧
    (honest x.length (candidate x) ↔ ¬φ.Satisfiable) ∧
    ∀ r, rawTest (page x.length) (candidate x) r≠[true] ↔
      ∃ t, terminal x.length r t ∧ CNF.eval (reading (arity x.length) t) φ=true := by
  dsimp only
  obtain ⟨_,b,u⟩ := measured (ranges φ.encode φ.encode.length)
  refine ⟨b,?_,fun r => ?_⟩
  · rw [honest,candidate,good u]
    simp only [read_all h (sufficient φ)]
    constructor
    · intro z p
      obtain ⟨x,l,f⟩ := (CNF.satisfiable_iff_short_witness φ).mp p
      have d := room φ.encode.length
      have k := CNF.maxVar_le_encode_length φ
      obtain ⟨t,w,e⟩ := send_time (n:=φ.encode.length) x (by omega)
      apply z t w
      rw [e,CNF.eval_append_replicate_false,f]
    exact fun p t _ g => p ⟨_,g⟩
  rw [candidate,unroll u]
  simp only [read_all h (sufficient φ)]

def input (x : Bits) := point (ThreeSAT.reduction x)
theorem match_sat (x : Bits) :
    let y := ThreeSAT.reduction x
    fit y.length (candidate y) ∧ (x∈SAT.language ↔ ¬honest y.length (candidate y)) := by
  have u := ThreeSAT.mem_language_iff_reduction_mem x
  obtain ⟨φ,e,l⟩ := BarrierRoundTrip.Lift.canonical x
  dsimp only
  rw [u,e,ThreeSAT.encode_mem_language_iff,(handles l).2.1,not_not]
  exact ⟨(handles l).1,and_iff_right l⟩

end
end KnotRoundTrip.Next.Shore.Pick
