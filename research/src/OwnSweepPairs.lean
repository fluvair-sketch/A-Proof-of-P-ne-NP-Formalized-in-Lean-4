import OwnSweepPairsData

/-! All four old symbols and all ordered selector pairs are tested
inside one polynomial-time predicate. Arbitrary-length positions
are compared before the address fields are clipped. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant.Tickets (Slot)
open scoped Classical
noncomputable section

private theorem every {α : Type} [Fintype α] {P : Bits → α → Prop}
    (test : ∀ i, FPPred (fun z => P z i)) : FPPred (fun z => ∀ i, P z i) := by
  have partialTest (s : Finset α) : FPPred (fun z => ∀ i ∈ s, P z i) := by
    induction s using Finset.induction_on with
    | empty => exact (FPPred.const True).of_iff (fun _ => by simp)
    | insert i s _ ih => exact ((test i).and ih).of_iff (fun _ => by simp)
  exact (partialTest Finset.univ).of_iff (fun _ => by simp)

private theorem some_test {α : Type} [Fintype α] {P : Bits → α → Prop}
    (test : ∀ i, FPPred (fun z => P z i)) : FPPred (fun z => ∃ i, P z i) := by
  have none := every (P := fun z i => ¬ P z i) (fun i => (test i).not)
  exact none.not.of_iff (fun _ => by simp)

private theorem at_zero : FPPred (fun z => position z = 0) := by
  have h := le_fp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) (constFn_mem_FP [])
  apply h.of_iff
  intro z
  change position z ≤ 0 ↔ position z = 0
  omega

private theorem admissible (g : Γ) : FPPred (fun z => g = Γ.start ↔ position z = 0) := by
  by_cases start : g = Γ.start
  · exact at_zero.of_iff (fun _ => by simp [start])
  exact at_zero.not.of_iff (fun _ => by simp [start])

private theorem positive_alias {h : ℕ} (nz : h ≠ 0) (i k : Slot) :
    location h i ≠ location h k ↔ location 1 i ≠ location 1 k := by
  fin_cases i <;> fin_cases k <;>
    simp [location,addr,Quant.Tickets.two,nz,Ne.symm nz]

theorem different_fp (i k : Slot) :
    FPPred (fun z => location (position z) i ≠ location (position z) k) := by
  have left := at_zero.and (FPPred.const (location 0 i ≠ location 0 k))
  have right := at_zero.not.and (FPPred.const (location 1 i ≠ location 1 k))
  apply (left.or right).of_iff
  intro z
  by_cases eq : position z = 0
  · simp [eq]
  simp only [eq,false_and,not_false_eq_true,true_and,false_or]
  exact (positive_alias eq i k).symm

private theorem field_width : UnaryFn fieldWidth :=
  ((UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 3)

private theorem address_fp (i : Slot) :
    (fun u => keepAddressBits (fieldWidth u) (location (position u) i)) ∈ FP := by
  have zero : (fun u => Nat.toBits (fieldWidth u) 0) ∈ FP :=
    field_fp field_width (constFn_mem_FP [])
  have one : (fun u => Nat.toBits (fieldWidth u) 1) ∈ FP :=
    field_fp field_width (constFn_mem_FP [true])
  have head := field_fp field_width (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  cases i with
  | inl i =>
    fin_cases i
    · exact Cobham.appendFn_mem_FP (constFn_mem_FP [false]) zero
    exact Cobham.appendFn_mem_FP (constFn_mem_FP [true]) zero
  | inr b =>
    cases b
    · exact Cobham.appendFn_mem_FP (constFn_mem_FP [false]) head
    exact Cobham.appendFn_mem_FP (constFn_mem_FP [true]) one

private theorem symbol_fp (g : Γ) (i : Slot) :
    (fun u => initialValueBits (old (pairFst u) g i)) ∈ FP := by
  cases i with
  | inl i => exact constFn_mem_FP (initialValueBits Γ.start)
  | inr b =>
    cases b
    · exact constFn_mem_FP (initialValueBits g)
    have h := Cobham.appendFn_mem_FP (constFn_mem_FP [false])
      (getBit_mem_FP pairFst_mem_FP (UnaryFn.const 0))
    apply mem_FP_of_eq h
    intro u
    simp only [old]
    cases (pairFst u)[0]?.getD false <;> rfl

theorem probe_fp (g : Γ) (i k : Slot) : probe g i k ∈ FP := by
  have header := take_mem_FP F_fp ((UnaryFn.const 5).mul field_width)
  have a := Cobham.appendFn_mem_FP (address_fp i) (address_fp k)
  have v := Cobham.appendFn_mem_FP (symbol_fp g i) (symbol_fp g k)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP header a) v

private theorem missing_fp (g : Γ) :
    FPPred (fun z => ∃ i k : Slot, location (position (pairSnd z)) i ≠
      location (position (pairSnd z)) k ∧ Select.absent (pairFst z) (probe g i k (pairSnd z))) := by
  apply some_test
  intro i
  apply some_test
  intro k
  exact ((different_fp i k).comp pairSnd_mem_FP).and
    (Select.absent_fp pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP (probe_fp g i k)))

theorem Bad_fp : FPPred Bad := by
  have test (g : Γ) := ((admissible g).comp pairSnd_mem_FP).not.or (missing_fp g)
  have all := every (P := fun z g =>
      ¬ (g = Γ.start ↔ position (pairSnd z) = 0) ∨
      ∃ i k : Slot, location (position (pairSnd z)) i ≠ location (position (pairSnd z)) k ∧
        Select.absent (pairFst z) (probe g i k (pairSnd z))) test
  apply ((R_fp.comp pairSnd_mem_FP).and all).of_iff
  intro z
  simp only [Bad,imp_iff_not_or]

private theorem keep_header {D : TMDesc} {w t : ℕ} (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (query D w t m a v).take (5*w) = typedInvHeader D w t m := by
  rw [format,List.append_assoc,List.take_left' (head_size m)]

variable {j : ℕ} (A : TM j) (D s : ℕ) (mask : Bits) (Z H : ℕ)
    (q : (machine A).toTM.Q) (y : Bits) {p : Bits}

theorem location_eq (h : ℕ) : location h = extendAddr (metaAt A q h) addr := by
  funext i
  cases i with
  | inl i => rfl
  | inr b => cases b <;> rfl

theorem probe_hit (r : Bits)
    (word : p = pair (Cylinder.desc A) (Menu.payload A D s mask (label Z H q.val y)))
    (g : Γ) (i k : Slot) :
    let m := metaAt A q (Nat.fromBits (pairSnd r))
    let l := extendAddr m addr
    probe g i k (pair p r) = query (machine A) (2*p.length+3) (Nat.fromBits (pairFst r)) m
      (Quant.Tickets.two (l i) (l k)) (Quant.Tickets.two (old p g i) (old p g k)) := by
  simp only [probe,fieldWidth,position,pairFst_pair,pairSnd_pair,hit A D s mask Z H q y r word,
    keep_header,location_eq A q]
  rw [format]
  rfl

theorem bad (c r : Bits)
    (word : p = pair (Cylinder.desc A) (Menu.payload A D s mask (label Z H q.val y))) :
    Bad (pair c (pair p r)) ↔ R (pair p r) ∧
      Broken A q p (Nat.fromBits (pairFst r)) (Nat.fromBits (pairSnd r)) c := by
  simp only [Bad,Broken,pairFst_pair,pairSnd_pair,position,location_eq A q,
    probe_hit A D s mask Z H q y r word]

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.probe_fp
#print axioms CoastlineQ.Own.Sweep.Bad_fp
#print axioms CoastlineQ.Own.Sweep.probe_hit
#print axioms CoastlineQ.Own.Sweep.bad
