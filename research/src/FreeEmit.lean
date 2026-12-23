import TapeCodes

/-! Emit a formula with free input bits. Find the beginning of the input
block by comparing the encodings on two different suffixes. This avoids
assuming that a whole-formula compiler also exposes its internal offsets. -/
namespace BarrierRoundTrip.TapeCuts
open Complexity Complexity.SAT
open CodeWindows (diff)
noncomputable section

def skipLen (c t h m : ℕ) := 2 + 2 * variableAt c t h m 0

theorem head_block (c t h m : ℕ) (pos : 0 < m) (b : Bool) :
    ∃ y, (block c t h m b).encode =
      List.replicate (skipLen c t h m) true ++ b :: y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [block,List.range_succ_eq_map,List.map_cons,CNF.encode_cons,Clause.encode_cons']
  simp only [inputLit,Lit.pos,Clause.encode_nil,List.append_nil,skipLen]
  rw [List.replicate_add]
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,List.append_assoc]
    exact ⟨_,rfl⟩
  | true =>
    simp only [ite_true,Nat.mul_succ,List.replicate_add,List.append_assoc]
    exact ⟨_,rfl⟩

def emitted (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) (b : Bool) :=
  (tableauCNFFlat N t (u ++ List.replicate m b)).encode

theorem emitted_eq (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) (b : Bool) :
    emitted N t u m b = (before N t u m).encode ++
      (block (Fintype.card N.Q) t u.length m b).encode ++ (after N t u.length m).encode := by
  rw [emitted,split,replicate_mid,List.length_replicate,CNF.encode_append,CNF.encode_append]

theorem break_at (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) (pos : 0 < m) :
    diff (emitted N t u m false) (emitted N t u m true) =
      (before N t u m).encode.length + skipLen (Fintype.card N.Q) t u.length m := by
  obtain ⟨a,left⟩ := head_block (Fintype.card N.Q) t u.length m pos false
  obtain ⟨b,right⟩ := head_block (Fintype.card N.Q) t u.length m pos true
  rw [emitted_eq,emitted_eq,left,right,← List.append_assoc,← List.append_assoc]
  rw [List.append_assoc _ (false::a),List.append_assoc _ (true::b),
    List.cons_append,List.cons_append,CodeWindows.diff_at,List.length_append,List.length_replicate]

def omitMiddle (a b : W) (skipLen len : ℕ) :=
  let lo := diff a b - skipLen
  a.take lo ++ a.drop (lo+len)

theorem extracted (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) (pos : 0 < m) :
    omitMiddle (emitted N t u m false) (emitted N t u m true)
      (skipLen (Fintype.card N.Q) t u.length m) (block (Fintype.card N.Q) t u.length m false).encode.length =
    (common N t u m).encode := by
  rw [omitMiddle,break_at N t u m pos,Nat.add_sub_cancel]
  rw [emitted_eq,common,CNF.encode_append,← List.length_append,List.drop_left,List.append_assoc,
    List.take_left]

def ticks (q : Polynomial ℕ) (u : W) (m : ℕ) := q.eval (u.length+m)

theorem emit_fp (N : NTM 1) (q : Polynomial ℕ) {u : W → W} {m : W → ℕ}
    (hu : u ∈ FP) (hm : UnaryFn m) (b : Bool) :
    (fun x => emitted N (ticks q (u x) (m x)) (u x) (m x) b) ∈ FP := by
  have input := Cobham.appendFn_mem_FP hu (hm.replicate_mem_FP b)
  refine mem_FP_of_eq (mem_FP_comp input (reductionFn_mem_FP N q)) fun x => ?_
  simp only [Function.comp_apply,reductionFn,List.length_append,List.length_replicate]
  rfl

theorem time_fp (q : Polynomial ℕ) {u : W → W} {m : W → ℕ}
    (hu : u ∈ FP) (hm : UnaryFn m) :
    UnaryFn (fun x => ticks q (u x) (m x)) := by
  have input := Cobham.appendFn_mem_FP hu hm.mem_FP
  apply (UnaryFn.length (polyRulerFn_mem_FP q input)).of_eq
  intro x
  rw [polyRuler_length,List.length_append,List.length_replicate]
  rfl

theorem common_fp (N : NTM 1) (q : Polynomial ℕ) {u : W → W} {m : W → ℕ}
    (hu : u ∈ FP) (hm : UnaryFn m) (pos : ∀ z, 0 < m z) :
    (fun x => (common N (ticks q (u x) (m x)) (u x) (m x)).encode) ∈ FP := by
  have ht := time_fp q hu hm
  have lo := emit_fp N q hu hm false
  have hi := emit_fp N q hu hm true
  let c := Fintype.card N.Q
  have v := variable_fp c ht (UnaryFn.length hu) hm (UnaryFn.const 0)
  have extra := (UnaryFn.const 2).add ((UnaryFn.const 2).mul v)
  have posn := (CodeWindows.diff_fp lo hi).sub extra
  have len := UnaryFn.length (zero_fp c ht (UnaryFn.length hu) hm)
  have crop := Cobham.appendFn_mem_FP (take_mem_FP lo posn) (drop_mem_FP lo (posn.add len))
  exact mem_FP_of_eq crop (fun x => extracted N _ _ _ (pos x))

theorem free_fp (N : NTM 1) (q : Polynomial ℕ) {u : W → W} {m : W → ℕ}
    (hu : u ∈ FP) (hm : UnaryFn m) (pos : ∀ z, 0 < m z) :
    (fun x => (free N (ticks q (u x) (m x)) (u x) (m x)).encode) ∈ FP := by
  have prefixCode := CodeWindows.shift_fp hm (common_fp N q hu hm pos)
  have control := switches_fp (Fintype.card N.Q) (time_fp q hu hm) (UnaryFn.length hu) hm
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP prefixCode control) fun x => ?_
  rw [CodeWindows.shift_formula,free,CNF.encode_append]

end
end BarrierRoundTrip.TapeCuts
#print axioms BarrierRoundTrip.TapeCuts.break_at
#print axioms BarrierRoundTrip.TapeCuts.extracted
#print axioms BarrierRoundTrip.TapeCuts.free_fp
