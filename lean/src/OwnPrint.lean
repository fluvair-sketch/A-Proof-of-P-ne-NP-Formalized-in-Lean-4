import OwnFilter
import QuantEarlyPrintWords

/-! Print the two-slot filter on the original query. A fixed predicate on
the states is tabulated once per machine. A work-head match reads the tape
tag and compares the two actual w-bit fields, paying for every bit. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM KnotRoundTrip.Next.Coast
open BoolFormula (var tru fls conj neg)
open Quant.Early
open scoped Classical
noncomputable section

namespace Print

private def Slice (x : List Bool) (i : ℕ) (s : List Bool) :=
  ∃ pre suf, x = pre ++ s ++ suf ∧ i = pre.length

variable {x s u : List Bool} {i j w : ℕ} {b : Bool} {D : TMDesc}

private theorem first_bit (h : Slice x i (b :: s)) : Table.atBit x i = b := by
  obtain ⟨pre,suf,rfl,rfl⟩ := h
  rw [Table.atBit, List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp

private theorem next_bits (h : Slice x i (b :: s)) : Slice x (i+1) s := by
  obtain ⟨pre,suf,rfl,rfl⟩ := h
  exact ⟨pre ++ [b], suf, by simp [List.append_assoc], by simp⟩

private def same (i j : ℕ) : ℕ → BoolFormula
  | 0 => tru
  | n+1 => conj (Table.branch i (var j) (neg (var j))) (same (i+1) (j+1) n)

private theorem same_cost (i j n : ℕ) : (same i j n).size = 10*n+1 := by
  induction n generalizing i j with
  | zero => simp [same, BoolFormula.size]
  | succ n ih =>
    rw [same, BoolFormula.size, Table.cost, ih]
    simp only [BoolFormula.size]
    omega

private theorem same_shape {p n : ℕ} (h : p ∈ (same i j n).vars) :
    p < i+n ∨ p < j+n := by
  induction n generalizing i j with
  | zero => simp [same, BoolFormula.vars] at h
  | succ n ih =>
    simp only [same, Table.branch, BoolFormula.vars, Finset.mem_union,
      Finset.mem_singleton] at h
    rcases h with ((rfl|rfl)|(rfl|rfl))|rest
    all_goals first | omega | have := ih rest; omega

private theorem same_eval {n : ℕ} (lhs : Slice x i s) (rhs : Slice x j u)
    (a : s.length = n) (c : u.length = n) :
    (same i j n).eval (Table.atBit x) = true ↔ s = u := by
  induction n generalizing i j s u with
  | zero =>
    simp [same, BoolFormula.eval, List.length_eq_zero_iff.mp a, List.length_eq_zero_iff.mp c]
  | succ n ih =>
    cases s with
    | nil => simp at a
    | cons l s =>
      cases u with
      | nil => simp at c
      | cons r u =>
        have tail := ih (next_bits lhs) (next_bits rhs) (by simpa using a) (by simpa using c)
        rw [same, BoolFormula.eval, Bool.and_eq_true, tail, Table.eval]
        cases l <;> cases r <;> simp [BoolFormula.eval, first_bit lhs, first_bit rhs]

private theorem fixed_bits (D : TMDesc) (j : ℕ) (word : List Bool)
    (size : j + word.length ≤ Native.width w) (P : Check D)
    (h : ∀ t m a v, Native.NativeFits w t m a →
      ∃ s, Slice (Native.query D w t m a v) j s ∧ s.length = word.length ∧
        (s = word ↔ P t m a v)) :
    Tests D w (6*word.length+3) P := by
  refine ⟨Words.exactWord j word, fun _ hj => (Words.exact_shape hj).trans_le size,
    Words.exact_cost _ _, ?_⟩
  intro t m a v fit
  obtain ⟨s,⟨pre,suf,loc,off⟩,len,eq⟩ := h t m a v fit
  exact (Words.field pre s suf loc off len).trans eq

private theorem state_eq (d : D.w < w) (q : D.toTM.Q) :
    Tests D w (6*w+3) (fun _ m _ _ => m.state = q) := by
  have bound (s : D.toTM.Q) : s.val < 2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) (Nat.pow_lt_pow_right (by decide) d)
  suffices Tests D w (6*(Nat.toBits w q.val).length+3) (fun _ m _ _ => m.state = q) by
    rwa [Nat.length_toBits] at this
  apply fixed_bits D w _ (by rw [Nat.length_toBits, Native.width]; omega)
  intro t m a v _
  let tail := Nat.toBits w m.inputHead ++ Nat.toBits w m.workHead ++ Nat.toBits w m.outHead ++
    (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1))
  refine ⟨Nat.toBits w m.state.val, ⟨Nat.toBits w t, tail, ?_, (Nat.length_toBits ..).symm⟩,
    by rw [Nat.length_toBits, Nat.length_toBits], ?_⟩
  · simp only [Native.format, Native.typedInvHeader, tail, List.append_assoc]
  exact ⟨fun e => Fin.ext (Native.faithful (bound _) (bound _) e), fun e => by rw [e]⟩

private theorem constant (D : TMDesc) (w : ℕ) (P : Prop) :
    Tests D w 1 (fun _ _ _ _ => P) := by
  by_cases h : P
  · exact ⟨tru, by simp [BoolFormula.vars], le_rfl,
      fun _ _ _ _ _ => by simp [BoolFormula.eval, h]⟩
  exact ⟨fls, by simp [BoolFormula.vars], le_rfl,
    fun _ _ _ _ _ => by simp [BoolFormula.eval, h]⟩

private def states (D : TMDesc) := (Finset.univ : Finset D.toTM.Q).toList

private theorem state_test (d : D.w < w) (P : D.toTM.Q → Prop) :
    Tests D w ((6*w+7)*(states D).length+1) (fun _ m _ _ => P m.state) := by
  have table := Tests.collect (D := D) (states D) (fun q _ m _ _ => m.state = q → P q)
    (fun q _ => (state_eq d q).implies (constant D w (P q)))
  apply table.adjust le_rfl
  intro _ m _ _
  exact ⟨fun h => h m.state (by simp [states]) rfl, fun h q _ e => e ▸ h⟩

private theorem out_one (d : D.w < w) :
    Tests D w (6*w+3) (fun _ m _ _ => m.outHead = 1) := by
  have one : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  suffices Tests D w (6*(Nat.toBits w 1).length+3) (fun _ m _ _ => m.outHead = 1) by
    rwa [Nat.length_toBits] at this
  apply fixed_bits D (4*w) _ (by rw [Nat.length_toBits, Native.width]; omega)
  intro t m a v fit
  let pre := Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead ++
    Nat.toBits w m.workHead
  let suf := (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1))
  refine ⟨Nat.toBits w m.outHead, ⟨pre,suf,?_,?_⟩, by rw [Nat.length_toBits, Nat.length_toBits],
    ⟨Native.faithful fit.2.2.2.1 one, fun e => by rw [e]⟩⟩
  · simp only [Native.format, Native.typedInvHeader, pre, suf, List.append_assoc]
  simp only [pre, List.length_append, Nat.length_toBits]
  omega

private def slot (w : ℕ) (r : Fin 2) := if r = 0 then 5*w else 6*w+1
private def tag : Native.Writable → Bool
  | .work _ => false
  | .out _ => true

private theorem addr_slice (t : ℕ) (m : Native.Meta D.toTM.Q) (a : Native.Addr)
    (v : Native.Ink) (r : Fin 2) :
    Slice (Native.query D w t m a v) (slot w r) (tag (a r) :: Nat.toBits w (index (a r))) := by
  rw [show tag (a r) :: Nat.toBits w (index (a r)) = Native.keepAddressBits w (a r) by
    cases a r <;> rfl]
  let h := Native.typedInvHeader D w t m
  let tail := Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1)
  fin_cases r
  · exact ⟨h, Native.keepAddressBits w (a 1) ++ tail,
      by simp only [Native.format, h, tail, List.append_assoc]; rfl, (Native.head_size m).symm⟩
  refine ⟨h ++ Native.keepAddressBits w (a 0), tail, ?_, ?_⟩
  · simp only [Native.format, h, tail, List.append_assoc]; rfl
  change 6*w+1 = (h ++ Native.keepAddressBits w (a 0)).length
  rw [List.length_append, Native.address_size, show h.length = 5*w from Native.head_size m]
  omega

private theorem index_bound {z : Native.Writable} (h : Native.addressAtMost (2^w-1) z) :
    index z < 2^w := by
  have := Nat.two_pow_pos w
  cases z <;> simp only [index, Native.addressAtMost] at * <;> omega

private theorem origin (D : TMDesc) (w : ℕ) (r : Fin 2) :
    Tests D w (6*w+3) (fun _ _ a _ => index (a r) = 0) := by
  suffices Tests D w (6*(Nat.toBits w 0).length+3) (fun _ _ a _ => index (a r) = 0) by
    rwa [Nat.length_toBits] at this
  apply fixed_bits D (slot w r+1) _ (by rw [Nat.length_toBits, Native.width, slot]; split <;> omega)
  intro t m a v fit
  exact ⟨_, next_bits (addr_slice t m a v r), by rw [Nat.length_toBits, Nat.length_toBits],
    ⟨Native.faithful (index_bound (fit.2.2.2.2 r)) (Nat.two_pow_pos w), fun e => by rw [e]⟩⟩

private theorem work_hit (D : TMDesc) (w : ℕ) (r : Fin 2) :
    Tests D w (10*w+4) (fun _ m a _ => a r = Native.Writable.work m.workHead) := by
  let j := slot w r
  refine ⟨conj (neg (var j)) (same (j+1) (3*w) w), ?_, ?_, ?_⟩
  · intro p hp
    have bound : j ≤ 6*w+1 := by unfold j slot; split <;> omega
    unfold Native.width
    simp only [BoolFormula.vars, Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with e | h
    · omega
    have := same_shape h
    omega
  · rw [BoolFormula.size, same_cost]
    simp only [BoolFormula.size]
    omega
  intro t m a v fit
  have head : Slice (Native.query D w t m a v) (3*w) (Nat.toBits w m.workHead) := by
    let pre := Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead
    let suf := Nat.toBits w m.outHead ++
      (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
      (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1))
    refine ⟨pre,suf,?_,?_⟩
    · simp only [Native.format, Native.typedInvHeader, pre, suf, List.append_assoc]
    simp only [pre, List.length_append, Nat.length_toBits]
    omega
  have addr := addr_slice (D := D) (w := w) t m a v r
  have eq := same_eval (next_bits addr) head (Nat.length_toBits ..) (Nat.length_toBits ..)
  have pos : Nat.toBits w (index (a r)) = Nat.toBits w m.workHead ↔ index (a r) = m.workHead :=
    ⟨Native.faithful (index_bound (fit.2.2.2.2 r)) fit.2.2.1, fun e => by rw [e]⟩
  simp only [j, BoolFormula.eval, Bool.and_eq_true, first_bit addr, eq, pos]
  cases a r <;> simp [tag, index]

private theorem letter (D : TMDesc) (w : ℕ) (r : Fin 2) (z : Γ) :
    Tests D w 15 (fun _ _ _ v => v r = z) := by
  let j := if r = 0 then 7*w+2 else 7*w+4
  suffices Tests D w (6*(Native.initialValueBits z).length+3) (fun _ _ _ v => v r = z) by
    rwa [Native.val_size] at this
  apply fixed_bits D j _ (by rw [Native.val_size, Native.width]; unfold j; split <;> omega)
  intro t m a v _
  refine ⟨Native.initialValueBits (v r), ?_, by rw [Native.val_size, Native.val_size],
    ⟨fun e => Native.symbols e, fun e => congrArg _ e⟩⟩
  let h := Native.typedInvHeader D w t m ++
    (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1))
  have len : h.length = 7*w+2 := by
    simp only [h, List.length_append, Native.head_size, Native.address_size]
    omega
  fin_cases r
  · exact ⟨h, Native.initialValueBits (v 1),
      by simp only [Native.format, h, List.append_assoc]; rfl, len.symm⟩
  refine ⟨h ++ Native.initialValueBits (v 0), [], ?_, ?_⟩
  · simp only [Native.format, h, List.append_nil, List.append_assoc]; rfl
  change 7*w+4 = (h ++ Native.initialValueBits (v 0)).length
  rw [List.length_append, Native.val_size, len]

private theorem slots {n : ℕ} (P : Fin 2 → Check D) (h : ∀ r, Tests D w n (P r)) :
    Tests D w (n+n+1) (fun t m a v => ∀ r, P r t m a v) := by
  apply ((h 0).both (h 1)).adjust le_rfl
  intro t m a v
  constructor
  · intro e r
    fin_cases r
    · exact e.1
    exact e.2
  exact fun e => ⟨e 0,e 1⟩

private theorem markers (D : TMDesc) (w : ℕ) :
    Tests D w (24*w+83) (fun _ _ a v => authentic a v) := by
  have each (r : Fin 2) :
      Tests D w (12*w+41) (fun _ _ a v => v r = Γ.start ↔ index (a r) = 0) := by
    have l := letter D w r Γ.start
    have p := origin D w r
    apply ((l.implies p).both (p.implies l)).adjust (by omega)
    intro _ _ _ _
    exact ⟨fun e => ⟨e.1,e.2⟩, fun e => ⟨e.mp,e.mpr⟩⟩
  apply (slots (fun r _ _ a v => v r = Γ.start ↔ index (a r) = 0) each).adjust (by omega)
  intros; rfl

private theorem no_zero (D : TMDesc) (w : ℕ) :
    Tests D w (20*w+49) (fun _ m a v => ∀ r, a r = Native.Writable.work m.workHead →
      v r ≠ Γ.zero) := by
  have each (r : Fin 2) :=
    (work_hit D w r).implies ((letter D w r Γ.zero).implies (constant D w False))
  apply (slots (fun r _ m a v => a r = Native.Writable.work m.workHead → v r ≠ Γ.zero)
    each).adjust (by omega)
  intros; rfl

end Print

open Print in
theorem filter_linear (D : TMDesc) (Z : Zones D.toTM) (strong : Bool) :
    ∃ K : ℕ, ∀ w : ℕ, D.w < w → Quant.Early.Tests D w (K*(w+1))
      (fun _ m a v => Hold Z strong m a v) := by
  refine ⟨21*(states D).length+160, ?_⟩
  intro w d
  have valid := state_test d Z.valid
  have marked := (state_test d Z.marked).implies (out_one d)
  have cold := state_test d (fun q => ¬Z.hot q)
  have low := (state_eq d Z.readLo).implies (no_zero D w)
  have extra := (constant D w (strong = true)).implies (cold.both low)
  apply (valid.both (marked.both ((markers D w).both extra))).adjust
  · simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_comm w (states D).length]
    omega
  intros; rfl

end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.filter_linear
