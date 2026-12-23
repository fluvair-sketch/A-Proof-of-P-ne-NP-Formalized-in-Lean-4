import ThirdWires
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Backwards pruning of native circuits, with shared and repeated
parents. The set of demanded absolute wires is updated once per source
gate. Only a demanded result causes its parents to be requested. -/
namespace CoastlineQ.Quant.Prune
open Complexity Complexity.CircuitCode
open NativeJoin (pin stores from_pool push output)

private theorem snoc (W : ℕ) (A : RawCircuit) (g : RawGate) :
    RawCircuit.TopologicallyWellFormed W (A ++ [g]) ↔
      A.TopologicallyWellFormed W ∧ g.WellFormedAt (W+A.length) := by
  rw [RawCircuit.topologicallyWellFormed_append_internal,RawCircuit.topologicallyWellFormed_cons]
  have empty : RawCircuit.TopologicallyWellFormed (W+A.length+1) [] := fun i => Fin.elim0 i
  rw [and_iff_left empty]

private theorem cost (A : RawCircuit) (g : RawGate) :
    (RawCircuit.encode (A ++ [g])).length = A.encode.length + g.input₀ + g.input₁ + 6 := by
  simp only [RawCircuit.encode,List.length_append,List.length_cons,List.length_nil,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,RawGate.encode,
    NatCode.encode,List.length_replicate]
  omega

private theorem readPin {A : RawCircuit} {x : List Bool} {i : ℕ} {b : Bool}
    (h : stores A x i b) : pin A i x = b := by
  obtain ⟨s,run,at_i⟩ := h
  simp [pin,run,at_i]

variable {W : ℕ} {A D : RawCircuit} {g : RawGate}

private theorem earlier (src : A.TopologicallyWellFormed W) (valid : g.WellFormedAt (W+A.length))
    {i : ℕ} (lt : i < W+A.length) (x : List Bool) (len : x.length = W) :
    pin (A ++ [g]) i x = pin A i x := by
  subst W
  have act := push g.op g.negated₀ g.negated₁ (from_pool src valid.1) (from_pool src valid.2)
  exact readPin (act.1 (from_pool src lt))

/-- One smaller or equal absolute wire works simultaneously for all inputs. -/
private structure Wire (W : ℕ) (A D : RawCircuit) (i j : ℕ) : Prop where
  down : j ≤ i
  bound : j < W + D.length
  same : ∀ x : List Bool, x.length = W → pin D j x = pin A i x

private theorem rebuild (src : A.TopologicallyWellFormed W) (valid : g.WellFormedAt (W+A.length))
    (dst : D.TopologicallyWellFormed W)
    (left : ∃ j, Wire W A D g.input₀ j) (right : ∃ j, Wire W A D g.input₁ j) :
    ∃ h : RawGate, h.WellFormedAt (W+D.length) ∧ h.input₀+h.input₁ ≤ g.input₀+g.input₁ ∧
      ∀ x : List Bool, x.length = W →
        pin (D ++ [h]) (W+D.length) x = pin (A ++ [g]) (W+A.length) x ∧
        RawCircuit.eval? (D ++ [h]) x = RawCircuit.eval? (A ++ [g]) x := by
  obtain ⟨i,li⟩ := left
  obtain ⟨j,rj⟩ := right
  let h : RawGate := ⟨g.op,i,j,g.negated₀,g.negated₁⟩
  refine ⟨h,⟨li.bound,rj.bound⟩,Nat.add_le_add li.down rj.down,?_⟩
  intro x len
  subst W
  have old : stores (A ++ [g]) x (x.length+A.length)
      (g.eval (pin A g.input₀ x) (pin A g.input₁ x)) :=
    (push g.op g.negated₀ g.negated₁ (from_pool src valid.1) (from_pool src valid.2)).2
  have new : stores (D ++ [h]) x (x.length+D.length)
      (g.eval (pin A g.input₀ x) (pin A g.input₁ x)) := by
    rw [←li.same x rfl,←rj.same x rfl]
    exact (push g.op g.negated₀ g.negated₁ (from_pool dst li.bound) (from_pool dst rj.bound)).2
  exact ⟨(readPin new).trans (readPin old).symm,(output new).trans (output old).symm⟩

private def weight (S : Finset ℕ) := ∑ i ∈ S, i

private theorem addWire (S : Finset ℕ) (i : ℕ) :
    weight (insert i S) ≤ weight S + i := by
  by_cases member : i ∈ S
  · rw [Finset.insert_eq_of_mem member]
    exact Nat.le_add_right _ _
  · rw [weight,Finset.sum_insert member,weight,Nat.add_comm]

private theorem parents (S : Finset ℕ) (g : RawGate) :
    weight (insert g.input₀ (insert g.input₁ S)) ≤ weight S + g.input₀ + g.input₁ := by
  have a := addWire (insert g.input₁ S) g.input₀
  have b := addWire S g.input₁
  omega

/-- Twice the minimum cost allowance for a retained prefix of size n.
The final output will be appended separately. -/
private def bill (W n : ℕ) := (n+1)*(n+1) + 2*W*n + 9*n + 1

private theorem increment (W n : ℕ) : bill W (n+1) = bill W n + 2*(W+n+6) := by
  unfold bill
  ring

private structure Kept (W : ℕ) (A D : RawCircuit) (S : Finset ℕ) : Prop where
  valid : D.TopologicallyWellFormed W
  count : D.length ≤ A.length
  price : D.encode.length + 6*A.length ≤ A.encode.length + 6*D.length
  bound : bill W D.length ≤ 2*(A.encode.length + weight S)
  map : ∀ i ∈ S, i < W+A.length → ∃ j, Wire W A D i j

/-- A requested output pays its original absolute index just once.
Erasing that demand pays for the new gate. Both parent indices are
already charged by the source gate's unary fields. -/
private theorem retain (A : RawCircuit) (S : Finset ℕ) (top : A.TopologicallyWellFormed W) :
    ∃ D, Kept W A D S := by
  induction A using List.reverseRecOn generalizing S with
  | nil =>
    refine ⟨[],top,le_rfl,le_rfl,?_,fun i _ lt => ⟨i,le_rfl,lt,fun _ _ => rfl⟩⟩
    change 2 ≤ 2*(1+weight S)
    omega
  | append_singleton A g ih =>
    obtain ⟨src,valid⟩ := (snoc W A g).mp top
    let p := W + A.length
    have srcLen : (A ++ [g]).length = A.length+1 := by simp
    by_cases used : p ∈ S
    · let R := insert g.input₀ (insert g.input₁ (S.erase p))
      obtain ⟨D,dst,small,cheap,bound,map⟩ := ih R src
      obtain ⟨h,good,price,effect⟩ := rebuild src valid dst
        (map _ (Finset.mem_insert_self _ _) valid.1)
        (map _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) valid.2)
      have dstLen : (D ++ [h]).length = D.length+1 := by simp
      refine ⟨D ++ [h],(snoc W D h).mpr ⟨dst,good⟩,?_,?_,?_,?_⟩
      · rw [srcLen,dstLen]
        exact Nat.succ_le_succ small
      · rw [srcLen,dstLen,cost,cost]
        omega
      · have rem : weight (S.erase p) + p = weight S :=
          Finset.sum_erase_add S (fun i => i) used
        have pay : weight R ≤ weight (S.erase p) + g.input₀ + g.input₁ := parents _ _
        have spare : W+D.length ≤ p := Nat.add_le_add_left small W
        rw [dstLen,increment,cost]
        omega
      · intro i mem lt
        rw [srcLen] at lt
        by_cases last : i = p
        · subst i
          refine ⟨W+D.length,Nat.add_le_add_left small W,?_,fun x l => (effect x l).1⟩
          rw [dstLen]
          omega
        have before : i < W+A.length := by unfold p at last;omega
        have m : i ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨last,mem⟩))
        obtain ⟨j,w⟩ := map i m before
        refine ⟨j,w.down,?_,?_⟩
        · rw [dstLen]
          exact lt_trans w.bound (by omega)
        · intro x l
          rw [earlier dst good w.bound x l,earlier src valid before x l,w.same x l]
    · obtain ⟨D,dst,small,cheap,bound,map⟩ := ih S src
      refine ⟨D,dst,?_,?_,?_,?_⟩
      · rw [srcLen];omega
      · rw [srcLen,cost];omega
      · rw [cost];omega
      · intro i mem lt
        have prior : i < W+A.length := by
          have ne : i ≠ p := fun eq => used (eq ▸ mem)
          rw [srcLen] at lt
          unfold p at ne
          omega
        obtain ⟨j,w⟩ := map i mem prior
        exact ⟨j,w.down,w.bound,fun x l => (w.same x l).trans (earlier src valid prior x l).symm⟩

/-- Direct pruning preserves every optional output. Each removed gate
saves at least its six fixed bits, including the unary count increment. -/
theorem prune {C : RawCircuit} (ok : C.WellFormed W) :
    ∃ D : RawCircuit, D.WellFormed W ∧ D.length ≤ C.length ∧
      D.encode.length + 6*(C.length-D.length) ≤ C.encode.length ∧
      D.length*D.length + 2*W*(D.length-1) + 9*D.length + 4 ≤ 2*C.encode.length ∧
      ∀ x : List Bool, x.length=W → D.eval? x=C.eval? x := by
  obtain ⟨A,g,rfl⟩ : ∃ A : RawCircuit, ∃ g : RawGate, C=A ++ [g] :=
    ⟨C.dropLast,C.getLast ok.1,(List.dropLast_append_getLast ok.1).symm⟩
  obtain ⟨src,valid⟩ := (snoc W A g).mp ok.2
  let S : Finset ℕ := insert g.input₀ (insert g.input₁ ∅)
  obtain ⟨D,dst,small,cheap,bound,map⟩ := retain A S src
  obtain ⟨h,good,price,effect⟩ := rebuild src valid dst
    (map _ (Finset.mem_insert_self _ _) valid.1)
    (map _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) valid.2)
  have srcLen : (A ++ [g]).length = A.length+1 := by simp
  have dstLen : (D ++ [h]).length = D.length+1 := by simp
  refine ⟨D ++ [h],⟨by simp,(snoc W D h).mpr ⟨dst,good⟩⟩,?_,?_,?_,fun x l => (effect x l).2⟩
  · rw [srcLen,dstLen]
    exact Nat.succ_le_succ small
  · rw [srcLen,dstLen,cost,cost]
    omega
  · have pay : weight S ≤ g.input₀ + g.input₁ := by
      have t := parents ∅ g
      rw [show weight ∅ = 0 by simp [weight],Nat.zero_add] at t
      exact t
    rw [dstLen,Nat.add_sub_cancel,cost]
    unfold bill at bound
    omega

/-- Choose a minimum gate count among circuits no more expensive than
the source. The quadratic inequality then holds against its own price. -/
theorem shrink_full {C : RawCircuit} (ok : C.WellFormed W) :
    ∃ D : RawCircuit, D.WellFormed W ∧ D.length ≤ C.length ∧
      D.encode.length ≤ C.encode.length ∧
      D.length*D.length + 2*W*(D.length-1) + 9*D.length + 4 ≤ 2*D.encode.length ∧
      ∀ x : List Bool, x.length=W → D.eval? x=C.eval? x := by
  classical
  let candidate (n : ℕ) := ∃ D : RawCircuit, D.WellFormed W ∧ D.length=n ∧
    D.encode.length ≤ C.encode.length ∧ ∀ x : List Bool, x.length=W → D.eval? x=C.eval? x
  have source : candidate C.length := ⟨C,ok,rfl,le_rfl,fun _ _ => rfl⟩
  have ex : ∃ n, candidate n := ⟨_,source⟩
  obtain ⟨D,hD,len,price,same⟩ := Nat.find_spec ex
  obtain ⟨E,hE,count,saved,bound,eq⟩ := prune hD
  have adm : candidate E.length := ⟨E,hE,rfl,by omega,fun x l => (eq x l).trans (same x l)⟩
  have equal : E.length = D.length :=
    le_antisymm count (len.trans_le (Nat.find_min' ex adm))
  rw [equal] at bound
  exact ⟨D,hD,len.trans_le (Nat.find_min' ex source),price,bound,same⟩

theorem shrink_paid {C : RawCircuit} (ok : C.WellFormed W) :
    ∃ D : RawCircuit, D.WellFormed W ∧ D.encode.length ≤ C.encode.length ∧
      D.length*D.length ≤ 2*C.encode.length ∧
      ∀ x : List Bool, x.length=W → D.eval? x=C.eval? x := by
  obtain ⟨D,hD,_,saved,bound,same⟩ := prune ok
  exact ⟨D,hD,by omega,by omega,same⟩

theorem shrink {C : RawCircuit} (ok : C.WellFormed W) :
    ∃ D : RawCircuit, D.WellFormed W ∧ D.length*D.length ≤ 2*C.encode.length ∧
      ∀ x : List Bool, x.length=W → D.eval? x=C.eval? x := by
  obtain ⟨D,hD,_,bound,same⟩ := shrink_paid ok
  exact ⟨D,hD,bound,same⟩

end CoastlineQ.Quant.Prune
#print axioms CoastlineQ.Quant.Prune.prune
#print axioms CoastlineQ.Quant.Prune.shrink_full
#print axioms CoastlineQ.Quant.Prune.shrink_paid
#print axioms CoastlineQ.Quant.Prune.shrink
