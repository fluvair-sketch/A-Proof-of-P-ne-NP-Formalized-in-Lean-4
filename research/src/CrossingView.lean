import CrossingHistory

/-! A horizontal state is exposed by its input length and the common prefix actually read so far. No unrestricted symbol of a rival is given to the subsequent optimization routine. There is no oracle in this definition. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
def exposed (M : TM j) (x : Bits) (t : ℕ) := x.take (extent M x t-1)
def state (M : TM j) (x : Bits) (t : ℕ) :=
  pair (List.replicate x.length true) (exposed M x t)
def consistent (b y : Bits) :=
  y.length=(pairFst b).length ∧ y.take (pairSnd b).length=pairSnd b

theorem by_bits {x y : Bits} (m : y.length=x.length) (k : ℕ) :
    agrees x y k ↔ y.take (k-1)=x.take (k-1) := by
  constructor
  · intro h
    apply List.ext_getElem (by rw [List.length_take,List.length_take,m])
    intro i p q
    rw [List.length_take] at p q
    have e := h (i+1) (by omega)
    have a : i < x.length := by omega
    have b : i < y.length := by omega
    rw [tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,
      List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at e
    change Γ.ofBool x[i]=Γ.ofBool y[i] at e
    rw [List.getElem_take,List.getElem_take]
    cases g : x[i] <;> cases d : y[i] <;> first | rfl | (rw [g,d] at e;contradiction)
  intro h i l
  cases i with
  | zero => rfl
  | succ i =>
    have a := congrArg (fun z : Bits => z[i]?) h
    have b : i < k-1 := by omega
    simp only [List.getElem?_take,b,ite_true] at a
    rw [tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,a]

theorem live (M : TM j) (x y : Bits) (t : ℕ) :
    consistent (state M x t) y ↔ y.length=x.length ∧ samePast M x y t := by
  simp only [state,consistent,pairFst_pair,pairSnd_pair,List.length_replicate]
  apply and_congr_right
  intro m
  rw [spatial,by_bits m]
  unfold exposed
  rw [List.length_take]
  by_cases b : extent M x t-1≤x.length
  · rw [min_eq_left b]
  rw [min_eq_right (le_of_not_ge b),List.take_of_length_le (by omega : y.length≤x.length),
    List.take_of_length_le (by omega : y.length≤extent M x t-1),
    List.take_of_length_le (by omega : x.length≤extent M x t-1)]

theorem equal_state (d : y.length=x.length) :
    state M x t=state M y t ↔ samePast M x y t := by
  constructor
  · intro s
    apply ((live M x y t).mp _).2
    rw [s,live];exact ⟨rfl,fun _ _ => rfl⟩
  intro h
  have f : extent M x t=extent M y t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have k := before M h (Nat.le_succ _)
      rw [extent,extent,ih k,pos_eq M k]
  rw [state,state,exposed,exposed,d,←f,((by_bits d _).mp ((spatial ..).mp h))]

theorem measured (M : TM j) (x : Bits) (t : ℕ) :
    (state M x t).length≤3*x.length+2 ∧ x.length≤(state M x t).length := by
  rw [state,pair_length,List.length_replicate,exposed,List.length_take]
  omega

end
end KnotRoundTrip.Next.Crossing
