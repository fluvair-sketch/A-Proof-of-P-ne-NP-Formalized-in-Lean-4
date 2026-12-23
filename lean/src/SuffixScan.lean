import StaticReturn
import Complexitylib.Classes.P.NatCodes

/-! For each fixed c, enumerate the first (n+2)^c suffixes, written
least-significant-bit first. At sufficiently high observation levels,
no true square can have a diagonal solution in this list. This measures
residual freedom; it is not an algorithmic time lower bound. -/
namespace BarrierRoundTrip.Suffix
open Complexity LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section
abbrev W := List Bool
abbrev I := Slot 7

def size (c : ℕ) (x : W) := (x.length+2)^c
def extend (x p : W) (i : ℕ) : W := p ++ Nat.toBitsLE (x.length+1-p.length) i
def short (c : ℕ) (x p : W) :=
  ∃ i < size c x, SAT.ThreeSAT.Witness x (extend x p i)

theorem exists_fp {n : W → ℕ} (hn : UnaryFn n) {r : W → Prop} (hr : FPPred r) :
    FPPred (fun z => ∃ i < n z, r (pair z (List.replicate i true))) := by
  apply (FPPred.lt (UnaryFn.const 0) (hn.count hr)).of_iff
  intro z
  rw [Finset.card_pos]
  simp only [Finset.Nonempty,Finset.mem_filter,Finset.mem_range]

theorem read (c : ℕ) : FPPred (fun z => short c (pairFst z) (pairSnd z)) := by
  let test := fun t => SAT.ThreeSAT.Witness (pairFst (pairFst t))
    (extend (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t).length)
  have a := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have b := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have bits := toBitsLE_mem_FP (((UnaryFn.length a).add (UnaryFn.const 1)).sub
    (UnaryFn.length b)) UnaryFn.index
  have word := Cobham.appendFn_mem_FP b bits
  have verify : FPPred (fun z => z ∈ pairLang SAT.ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
  have step : FPPred test := (verify.comp (mem_FP_pair a word)).of_iff
    (fun _ => mem_pairLang_pair _ _ _)
  have m : UnaryFn (fun z => size c (pairFst z)) :=
    ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 2)).pow_const c
  exact (exists_fp m step).of_iff fun _ => by
    simp only [test,pairFst_pair,pairSnd_pair,List.length_replicate,short]

theorem sound {c : ℕ} {x p : W} (h : short c x p) : yes (x,p) := by
  obtain ⟨i,_,sat⟩ := h
  exact ⟨_,sat,List.prefix_append _ _⟩

theorem cutoff (c : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∀ (q : Query) (A : Panel 7),
    Square k q A → ∀ i j, ¬short c q.1 (A i j) := by
  let D : Language := {w | short c (pairFst w) (pairSnd w)}
  have hit (x p : W) : pair x p ∈ D ↔ short c x p := by
    simp only [D,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  obtain ⟨K,visible⟩ := (test_iff D).mp (FPPred.mem_P (read c))
  refine ⟨K,fun k ge q A sq i j good => ?_⟩
  have eq : j=i := ((sq.1 i).2 j).mp (sound good)
  subst j
  obtain ⟨r,ne⟩ : ∃ r : I, i ≠ r := by
    cases i with
    | none => exact ⟨some 0,by decide⟩
    | some _ => exact ⟨none,by simp⟩
  have same : pair q.1 (A i i) ∈ D ↔ pair q.1 (A r i) ∈ D :=
    decide_eq_decide.mp ((visible.mono ge).constant_on_types (u:=pair q.1 (A i i))
      (v:=pair q.1 (A r i)) (sq.2.2.2 i r i))
  rw [hit,hit] at same
  exact ne (((sq.1 r).2 i).mp (sound (same.mp good)))

private theorem zeros (b : W) (n : ℕ) :
    Nat.fromBitsLE (b ++ List.replicate n false) = Nat.fromBitsLE b := by
  induction b with
  | nil =>
    rw [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Nat.fromBitsLE_cons,ih]
      rfl
  | cons a b ih =>
    rw [List.cons_append,Nat.fromBitsLE_cons,Nat.fromBitsLE_cons,ih]

theorem counted {c : ℕ} {x p t : W} (ok : SAT.ThreeSAT.Witness x (p++t))
    (small : Nat.fromBitsLE t < size c x) : short c x p := by
  have le := SAT.ThreeSAT.witness_length_le _ _ ok
  rw [List.length_append] at le
  let n := x.length+1-p.length-t.length
  let u := t ++ List.replicate n false
  have len : u.length = x.length+1-p.length := by
    unfold u
    rw [List.length_append,List.length_replicate]
    unfold n; omega
  have inj : Nat.toBitsLE (x.length+1-p.length) (Nat.fromBitsLE t) = u := by
    have eq := Nat.toBitsLE_fromBitsLE u
    rw [len,show Nat.fromBitsLE u = Nat.fromBitsLE t from zeros t n] at eq
    exact eq
  refine ⟨_,small,?_⟩
  rw [extend,inj]
  obtain ⟨⟨φ,code,_,ev⟩,syntaxOk⟩ := ok
  refine ⟨⟨φ,code,?_,?_⟩,syntaxOk⟩
  · rw [List.length_append,len];omega
  · unfold u
    rw [← List.append_assoc,SAT.CNF.eval_append_replicate_false,ev]

theorem lower (c : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∀ (q : Query) (A : Panel 7),
    Square k q A → ∀ i j t, SAT.ThreeSAT.Witness q.1 (A i j ++ t) →
      (q.1.length+2)^c ≤ Nat.fromBitsLE t := by
  obtain ⟨K,h⟩ := cutoff c
  exact ⟨K,fun k ge q A sq i j t ok =>
    le_of_not_gt (fun small => h k ge q A sq i j (counted ok small))⟩

end
end BarrierRoundTrip.Suffix
#print axioms BarrierRoundTrip.Suffix.read
#print axioms BarrierRoundTrip.Suffix.cutoff
#print axioms BarrierRoundTrip.Suffix.lower
