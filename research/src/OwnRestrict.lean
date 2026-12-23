import OwnBatch
import Complexitylib.Classes.PPoly.Defs
import Complexitylib.Circuits.Family

/-! Fix a prefix of a typed circuit, retaining its DAG. Two shared
constant wires replace the prefix. Each old gate is copied once with
its original negation flags. A final output gate reads the selected pin. -/
namespace CoastlineQ.Own.Restrict
open Complexity Complexity.CircuitCode
open Quant.Binary (observe)
open Bus (Inputs Has)
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {A : RawCircuit} {N k W : ℕ}

private def word (S : Inputs X) (pre : List Bool) (len : pre.length+S.w = N) (x : X) :
    BitString N :=
  BitString.ofList (pre ++ S.bits x) (by rw [List.length_append,S.size,len])

private theorem inputs (S : Inputs X) (pre : List Bool) (len : pre.length+S.w = N) :
    ∃ D : RawCircuit, D.TopologicallyWellFormed S.w ∧ D.length ≤ 2 ∧
      ∀ i : Fin N, Has S D (fun x => word S pre len x i = true) := by
  obtain ⟨C,c,no⟩ := (Bus.constant S [] (false = true)).make (Bus.initial S)
  obtain ⟨D,d,yes⟩ := Bus.constant S [] (true = true) C _ c
  have both (b : Bool) : Has S D (fun _ => b = true) := by
    cases b
    · exact d.keep no
    exact yes
  refine ⟨D,d.top,(c.trans d).fee,?_⟩
  intro i
  by_cases fixed : i.val < pre.length
  · apply (both pre[i.val]).change
    intro x
    simp [word,BitString.ofList,List.get_eq_getElem,List.getElem_append_left fixed]
  apply Bus.input (i := i.val-pre.length) d.top (by omega)
  intro x
  have l : i.val-pre.length < (S.bits x).length := by rw [S.size]; omega
  simp [word,BitString.ofList,List.get_eq_getElem,List.getElem_append_right (le_of_not_gt fixed),l]

private theorem bit_value (b : Bool) {d : Decidable (b = true)} :
    @decide (b = true) d = b := Bool.eq_iff_iff.mpr decide_eq_true_iff

private theorem compile_gate (top : A.TopologicallyWellFormed S.w)
    (g : Gate Basis.andOr2 W) (wires : X → BitString W)
    (pins : ∀ j, Has S A (fun x => wires x (g.inputs j) = true)) :
    ∃ D, Bus.More S A D 1 ∧ Has S D (fun x => g.eval (wires x) = true) := by
  obtain ⟨op,n,ar,get,neg⟩ := g
  have eq : n = 2 := ar
  subst n
  change AndOrOp at op
  refine Bus.gate top (pins 0) (pins 1) op (neg 0) (neg 1) ?_
  intro x
  cases op <;> simp only [bit_value,RawGate.eval,Gate.eval,Basis.andOr2,
    AndOrOp.eval_two_and,AndOrOp.eval_two_or]

private theorem prefix_gates [NeZero N] (C : Circuit Basis.andOr2 N 1 k)
    (v : X → BitString N) (top : A.TopologicallyWellFormed S.w)
    (start : ∀ i : Fin N, Has S A (fun x => v x i = true)) (n : ℕ) (le : n ≤ k) :
    ∃ D, Bus.More S A D n ∧
      ∀ i : Fin (N+k), i.val < N+n → Has S D (fun x => C.wireValue (v x) i = true) := by
  induction n with
  | zero =>
    refine ⟨A,Bus.More.refl S top,fun i hi => ?_⟩
    apply (start ⟨i.val,hi⟩).change
    intro x
    rw [C.wireValue_of_lt _ _ hi]
  | succ n ih =>
    obtain ⟨D,d,old⟩ := ih (by omega)
    let j : Fin k := ⟨n,le⟩
    obtain ⟨E,e,new⟩ := compile_gate d.top (C.gates j) (fun x => C.wireValue (v x))
      (fun r => old _ (C.acyclic j r))
    refine ⟨E,d.trans e,?_⟩
    intro i hi
    by_cases earlier : i.val < N+n
    · exact e.keep (old i earlier)
    apply new.change
    intro x
    rw [C.wireValue_of_not_lt _ _ (by omega)]
    have hit : (⟨i.val-N,by omega⟩ : Fin k) = j := Fin.ext (by dsimp [j]; omega)
    rw [hit]

theorem slice {N k : ℕ} [NeZero N] (pre : List Bool) (w : ℕ) (pos : 0 < w)
    (len : pre.length+w = N) (C : Circuit Basis.andOr2 N 1 k) :
    ∃ G : RawCircuit, G.WellFormed w ∧ G.length ≤ C.size+4 ∧
      ∀ x : List Bool, ∀ h : x.length = w, observe G x =
        C.eval (BitString.ofList (pre++x) (by rw [List.length_append,h,len])) 0 := by
  let S : Inputs {x : List Bool // x.length=w} := ⟨w,Subtype.val,fun x => x.property,pos⟩
  let v := word S pre len
  obtain ⟨A,a,fee,ready⟩ := inputs S pre len
  obtain ⟨D,d,map⟩ := prefix_gates (S := S) C v a ready k le_rfl
  obtain ⟨E,e,out⟩ := compile_gate d.top (C.outputs 0) (fun x => C.wireValue (v x))
    (fun j => map _ ((C.outputs 0).inputs j).isLt)
  obtain ⟨G,g,final,read⟩ := Bus.output e.top out
  refine ⟨G,g,?_,?_⟩
  · have := (d.trans e).fee
    unfold Circuit.size
    omega
  intro x h
  have result := read ⟨x,h⟩
  simp only [bit_value] at result
  change (G.eval? (S.bits ⟨x,h⟩)).getD false = _
  rw [result]
  rfl

private theorem fixed_length (F : CircuitFamily Basis.andOr2) (pre : List Bool)
    (w : ℕ) (pos : 0 < w) (n : ℕ) (len : pre.length+w = n+1) :
    ∃ G : RawCircuit, G.WellFormed w ∧ G.length ≤ F.size (n+1)+4 ∧
      ∀ x : List Bool, x.length = w → observe G x = F.evalList (pre++x) := by
  obtain ⟨G,top,fee,read⟩ := slice pre w pos len (F.circuit (n+1))
  refine ⟨G,top,fee,fun x h => ?_⟩
  have eq : (pre++x).length = n+1 := by rw [List.length_append,h,len]
  rw [read x h]
  simpa using (F.evalList_toList (BitString.ofList (pre++x) eq)).symm

theorem prefix_family {L : Language} {s : ℕ → ℕ} (h : L ∈ Complexity.SIZE s)
    (pre : List Bool) (w : ℕ) (pos : 0 < w) :
    ∃ G : RawCircuit, G.WellFormed w ∧ G.length ≤ s (pre.length+w)+4 ∧
      ∀ x : List Bool, x.length = w → (observe G x = true ↔ pre++x ∈ L) := by
  obtain ⟨F,decides,cost⟩ := h
  obtain ⟨n,len⟩ : ∃ n, pre.length+w = n+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨G,top,fee,read⟩ := fixed_length F pre w pos n len
  refine ⟨G,top,?_,fun x hx => ?_⟩
  · rw [len]
    exact fee.trans (Nat.add_le_add_right (cost _) _)
  rw [read x hx,← show F.language = L from decides]
  rfl

theorem family {L : Language} {s : ℕ → ℕ} (h : L ∈ Complexity.SIZE s)
    (p : List Bool) (w : ℕ) (pos : 0 < w) :
    ∃ G : RawCircuit, G.WellFormed w ∧ G.length ≤ s (2*p.length+2+w)+4 ∧
      ∀ x : List Bool, x.length = w → (observe G x = true ↔ pair p x ∈ L) := by
  have g := prefix_family h (delimit p) w pos
  rw [delimit_length] at g
  exact g

end
end CoastlineQ.Own.Restrict
#print axioms CoastlineQ.Own.Restrict.slice
#print axioms CoastlineQ.Own.Restrict.prefix_family
#print axioms CoastlineQ.Own.Restrict.family
