import OwnNeedleSnapshot
import OwnNeedleTail

/-! The inputs to the common tail are exactly the memo wires of
the variable prefix. No parameter is passed on an extra tape. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits)
open Quant
open Bus (Inputs Reading Has)
open Slice.Bank
open scoped Classical
noncomputable section

variable {X : Type} (S : Inputs X) (D : RawCircuit) (b : ℕ) (low : ℕ → X → Prop)

abbrev Index (X : Type) (b : ℕ) := X × Fin (2^(b+b))

def available := S.w+D.length

def bundle (x : Index X b) :=
  values D (available S D) (2^b) (x.2.val/2^b) (decide (low (x.2.val%2^b) x.1)) (S.bits x.1)

def panel (wf : D.TopologicallyWellFormed S.w) : Inputs (Index X b) where
  w := 2*available S D+1+(3*2^b+1)
  bits := bundle S D b low
  size x := by
    have w : D.TopologicallyWellFormed (S.bits x.1).length := by rw [S.size];exact wf
    have len : (pins D (S.bits x.1)).length=available S D := by rw [count w,S.size];rfl
    rw [bundle,values,List.length_append,data_size len,
      pulse_size _ _ (quotient b x.2.isLt)]
  live := by omega

variable {S D b low} (wf : D.TopologicallyWellFormed S.w)

theorem kept {p : X → Prop} (saved : Has S D p) :
    Has (panel S D b low wf) [] (fun x => p x.1) := by
  obtain ⟨i,small,read⟩ := saved
  refine Bus.input (i:=i) (Bus.initial (panel S D b low wf)) ?_ ?_
  · change i<2*(S.w+D.length)+1+(3*2^b+1)
    omega
  intro x
  have top : D.TopologicallyWellFormed (S.bits x.1).length := by rw [S.size];exact wf
  have len : (pins D (S.bits x.1)).length=available S D := by rw [count top,S.size];rfl
  change (bundle S D b low x)[i]?=_
  rw [bundle,values,List.getElem?_append_left (by rw [data_size len,available];omega),
    early len small]
  exact pinValue (read x.1)

theorem flags (k : ℕ) (lt : k<2^b) :
    Has (panel S D b low wf) [] (fun x => x.2.val/2^b = k) ∧
    Has (panel S D b low wf) [] (fun x => x.2.val/2^b = k ∧ low (x.2.val%2^b) x.1) := by
  let n := 2*available S D+1
  let R := panel S D b low wf
  have first : n+3*k+2<R.w := by change n+3*k+2<n+(3*2^b+1);omega
  have read (x : Index X b) (i : ℕ) :
      (R.bits x)[n+i]?=(pulse (2^b) (x.2.val/2^b) (decide (low (x.2.val%2^b) x.1)))[i]? := by
    have top : D.TopologicallyWellFormed (S.bits x.1).length := by rw [S.size];exact wf
    have len : (pins D (S.bits x.1)).length=available S D := by rw [count top,S.size];rfl
    change (bundle S D b low x)[n+i]?=_
    rw [bundle,values,List.getElem?_append_right (by rw [data_size len];exact Nat.le_add_right n i),
      data_size len]
    change (pulse _ _ _)[n+i-n]?=_
    rw [Nat.add_sub_cancel_left]
  constructor
  · apply Bus.input (Bus.initial R) first
    intro x
    rw [Nat.add_assoc,read x]
    exact (signals (quotient _ x.2.isLt) lt _).2.trans
      (congrArg some (decide_eq_decide.mpr eq_comm))
  apply Bus.input (Bus.initial R) (show n+3*k<R.w by omega)
  intro x
  rw [read x,(signals (quotient _ x.2.isLt) lt _).1]
  by_cases eq : k=x.2.val/2^b
  · simp [eq]
  simp [eq,Ne.symm eq]

variable (P : Packet) (b : ℕ) (C D : RawCircuit)

theorem shared (g : Ready P b C D) :
    ∃ E, E.WellFormed (2*available (Bus.panel P.D P.w) D+1+(3*2^b+1)) ∧
      E.length≤4*(2^b+1) ∧
      ∀ (x : Reading P.D P.w) (T : ℕ), T<2^(b+b) →
       (Binary.observe E (values D (available (Bus.panel P.D P.w) D)
         (2^b) (T/2^b) (decide (lower P b (T%2^b) x)) ((Bus.panel P.D P.w).bits x)) = true ↔
        inv P C x.t x.m x.a x.v=true ∧ x.t≤T ∧ ¬(x.t=T ∧ x.a=Slice.heads x.m)) := by
  let R := Bus.panel P.D P.w
  let J := panel R D b (lower P b) g.top
  have a (k : ℕ) (l : k<2^b) := flags (S:=R) (low:=lower P b) g.top k l
  obtain ⟨E,ok,fee,agree⟩ := tail P b C J Prod.fst (fun x => x.2.val) (fun x => x.2.isLt)
    (fun k l => kept g.top (g.equal k l)) (fun k l => kept g.top (g.high k l))
    (fun k l => (a k l).1) (fun k l => (a k l).2)
  exact ⟨E,ok,fee,fun x T lt => agree (x,⟨T,lt⟩)⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.flags
#print axioms CoastlineQ.Own.Needle.shared
