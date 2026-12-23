import OwnBareBank

/-! Clock zero selects the unmodified block vector. Every positive
threshold selects a single block. They all have identical lengths,
so one tail can be used on the real memo wires in every case. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits)
open Quant
open Bus (Inputs Reading Has)
open Slice.Bank (Ready lower upper quotient)
open Needle (Index available pins data)
open scoped Classical
noncomputable section

def voltage (d j T : ℕ) (b : Bool) :=
  if T=0 then List.replicate (2*d) false else pulse d j b

theorem volt_size {j d : ℕ} (lt : j<d) (T : ℕ) (v : Bool) :
    (voltage d j T v).length=2*d := by
  unfold voltage
  split
  · simp
  simp only [pulse,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem voltage_at {b k T : ℕ} (lt : T<2^(b+b)) (l : k<2^b) (v : Bool) :
    (voltage (2^b) (T/2^b) T v)[2*k]?=some (if selected b T k then v else false) ∧
    (voltage (2^b) (T/2^b) T v)[2*k+1]?=some (decide (selected b T k)) := by
  by_cases e : T=0
  · simp [voltage,e,selected,show 2*k<2*2^b by omega,show 2*k+1<2*2^b by omega]
  have same : selected b T k ↔ k=T/2^b := by
    simp [selected,Nat.pos_of_ne_zero e,eq_comm]
  simpa only [voltage,ite_eq_right e,same] using signals (quotient b lt) l v

variable {X : Type} (S : Inputs X) (D : RawCircuit) (b : ℕ) (low : ℕ → X → Prop)

def values (D : RawCircuit) (s b T : ℕ) (y : Bool) (x : Bits) :=
  data (pins D x) s ++ voltage (2^b) (T/2^b) T y

def bundle (x : Index X b) :=
  values D (available S D) b x.2.val (decide (low (x.2.val%2^b) x.1)) (S.bits x.1)

def panel (wf : D.TopologicallyWellFormed S.w) : Inputs (Index X b) where
  w := 2*available S D+1+2*2^b
  bits := bundle S D b low
  size x := by
    have w : D.TopologicallyWellFormed (S.bits x.1).length := by rw [S.size];exact wf
    have len : (pins D (S.bits x.1)).length=available S D := by rw [Needle.count w,S.size];rfl
    rw [bundle,values,List.length_append,Needle.data_size len,volt_size (quotient b x.2.isLt)]
  live := by omega

variable {S D b low} (wf : D.TopologicallyWellFormed S.w)

theorem kept {p : X → Prop} (saved : Has S D p) :
    Has (panel S D b low wf) [] (fun x => p x.1) := by
  obtain ⟨i,small,read⟩ := saved
  refine Bus.input (i:=i) (Bus.initial (panel S D b low wf)) ?_ ?_
  · change i<2*(S.w+D.length)+1+2*2^b
    omega
  intro x
  have top : D.TopologicallyWellFormed (S.bits x.1).length := by rw [S.size];exact wf
  have len : (pins D (S.bits x.1)).length=available S D := by rw [Needle.count top,S.size];rfl
  change (bundle S D b low x)[i]?=_
  rw [bundle,values,List.getElem?_append_left (by rw [Needle.data_size len,available];omega),
    Needle.early len small]
  exact Needle.pinValue (read x.1)

theorem flags (k : ℕ) (lt : k<2^b) :
    Has (panel S D b low wf) [] (fun x => selected b x.2.val k) ∧
    Has (panel S D b low wf) [] (fun x => selected b x.2.val k ∧ low (x.2.val%2^b) x.1) := by
  let n := 2*available S D+1
  let R := panel S D b low wf
  have first : n+2*k+1<R.w := by change n+2*k+1<n+2*2^b;omega
  have read (x : Index X b) (i : ℕ) :
      (R.bits x)[n+i]?=(voltage (2^b) (x.2.val/2^b) x.2.val (decide (low (x.2.val%2^b) x.1)))[i]? := by
    have top : D.TopologicallyWellFormed (S.bits x.1).length := by rw [S.size];exact wf
    have len : (pins D (S.bits x.1)).length=available S D := by rw [Needle.count top,S.size];rfl
    change (bundle S D b low x)[n+i]?=_
    rw [bundle,values,List.getElem?_append_right (by rw [Needle.data_size len];exact Nat.le_add_right n i),
      Needle.data_size len]
    change (voltage _ _ _ _)[n+i-n]?=_
    rw [Nat.add_sub_cancel_left]
  constructor
  · apply Bus.input (Bus.initial R) first
    intro x
    rw [Nat.add_assoc,read x]
    exact (voltage_at x.2.isLt lt _).2
  apply Bus.input (Bus.initial R) (show n+2*k<R.w by omega)
  intro x
  rw [read x,(voltage_at x.2.isLt lt _).1]
  by_cases a : selected b x.2.val k <;> simp [a]

variable (P : Packet) (Q : P.D.toTM.Q → Prop) (b : ℕ) (C D : RawCircuit)

theorem shared (g : Ready P b C D) (h : guards P Q D) :
    ∃ E, E.WellFormed (2*available (Bus.panel P.D P.w) D+1+2*2^b) ∧ E.length≤7*(2^b+1) ∧
      ∀ (x : Reading P.D P.w) (T : ℕ), T<2^(b+b) →
       (Binary.observe E (values D (available (Bus.panel P.D P.w) D)
         b T (decide (lower P b (T%2^b) x)) ((Bus.panel P.D P.w).bits x)) = true ↔
        if T=0 then Q x.m.state else
          inv P C x.t x.m x.a x.v=true ∧ x.t≤T ∧ ¬(x.t=T ∧ x.a=Slice.heads x.m)) := by
  let R := Bus.panel P.D P.w
  let J := panel R D b (lower P b) g.top
  have a (k : ℕ) (l : k<2^b) := flags (S:=R) (low:=lower P b) g.top k l
  obtain ⟨E,ok,fee,agree⟩ := tail P Q b C J Prod.fst (fun x => x.2.val) (fun x => x.2.isLt)
    (fun k l => kept g.top (g.equal k l)) (fun k l => kept g.top (g.high k l))
    (fun k l => (a k l).1) (fun k l => (a k l).2) (kept g.top h)
  exact ⟨E,ok,fee,fun x T lt => agree (x,⟨T,lt⟩)⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.voltage_at
#print axioms CoastlineQ.Own.Bare.shared
