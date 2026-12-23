import FreeTape
import CodeWindows

/-! Arithmetic of the emitted binary strings. All data-dependent clause
indices are computed by unary polynomial-time maps. -/
namespace BarrierRoundTrip.TapeCuts
open Complexity Complexity.SAT Complexity.SAT.Tableau
noncomputable section

theorem variable_fp (c : ℕ) {t h m j : W → ℕ} (ht : UnaryFn t) (hh : UnaryFn h)
    (hm : UnaryFn m) (hj : UnaryFn j) :
    UnaryFn (fun z => variableAt c (t z) (h z) (m z) (j z)) := by
  have p := (ht.add (hh.add hm)).add (UnaryFn.const 1)
  have place := (hh.add (UnaryFn.const 1)).add hj
  have tag := ((UnaryFn.const 2).mul (ht.add (UnaryFn.const 1))).add (UnaryFn.const 0)
  have layer := (tag.mul (UnaryFn.const (max c 3))).add (UnaryFn.const 0)
  have pos := (layer.mul (p.add (UnaryFn.const 2))).add place
  exact (pos.mul (UnaryFn.const 4)).add (UnaryFn.const 0)

theorem emit_lit (b : Bool) {v : W → ℕ} (hv : UnaryFn v)
    {c : W → Clause} (rest : (fun z => Clause.encode (c z)) ∈ FP) :
    (fun z => Clause.encode (⟨b,v z⟩ :: c z)) ∈ FP := by
  have run := ((UnaryFn.const 2).mul hv).mem_FP
  have body := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [b,b]) run) (constFn_mem_FP [false,true])
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP body rest) ?_
  intro z
  exact (Clause.encode_cons' ⟨b,v z⟩ (c z)).symm

theorem emit_clause {c : W → Clause} {t : W → CNF}
    (first : (fun z => Clause.encode (c z)) ∈ FP) (rest : (fun z => CNF.encode (t z)) ∈ FP) :
    (fun z => CNF.encode (c z :: t z)) ∈ FP :=
  Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP first (constFn_mem_FP [true,false])) rest

theorem emit_array {m : W → ℕ} (hm : UnaryFn m) (a : W → ℕ → CNF)
    (part : (fun z => (a (pairFst z) (pairSnd z).length).encode) ∈ FP) :
    (fun z => CNF.encode ((List.range (m z)).flatMap (a z))) ∈ FP := by
  have emit := flatMap_range_mem_FP part hm.mem_FP
  refine mem_FP_of_eq emit fun z => ?_
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  generalize List.range (m z) = js
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.flatMap_cons,List.flatMap_cons,CNF.encode_append,ih]

theorem switches_fp (c : ℕ) {t h m : W → ℕ} (ht : UnaryFn t) (hh : UnaryFn h) (hm : UnaryFn m) :
    (fun z => (switches c (t z) (h z) (m z)).encode) ∈ FP := by
  have nilC : (fun _ : W => Clause.encode []) ∈ FP := constFn_mem_FP _
  have nilF : (fun _ : W => CNF.encode []) ∈ FP := constFn_mem_FP _
  refine emit_array hm (fun z => part c (t z) (h z) (m z)) ?_
  have hV := variable_fp c ht.lift hh.lift hm.lift UnaryFn.index
  have left := emit_lit true UnaryFn.index (emit_lit true (hV.add hm.lift) nilC)
  have right := emit_lit false UnaryFn.index
    (emit_lit true ((hV.add (UnaryFn.const 1)).add hm.lift) nilC)
  exact emit_clause left (emit_clause right nilF)

def block (c t h m : ℕ) (b : Bool) : CNF :=
  (List.range m).map fun j => [inputLit c t h m j b]

theorem replicate_mid (c t h m : ℕ) (b : Bool) :
    mid c t h (List.replicate m b) = block c t h m b := by
  simp only [mid,block,List.length_replicate]
  apply List.map_congr_left
  intro j mem
  have inside := List.mem_range.mp mem
  simp [value,List.getElem?_replicate,inside]

theorem zero_fp (c : ℕ) {t h m : W → ℕ} (ht : UnaryFn t) (hh : UnaryFn h) (hm : UnaryFn m) :
    (fun z => (block c (t z) (h z) (m z) false).encode) ∈ FP := by
  let a : W → ℕ → CNF := fun z j => [[inputLit c (t z) (h z) (m z) j false]]
  have nilC : (fun _ : W => Clause.encode []) ∈ FP := constFn_mem_FP _
  have nilF : (fun _ : W => CNF.encode []) ∈ FP := constFn_mem_FP _
  have hV := variable_fp c ht.lift hh.lift hm.lift UnaryFn.index
  have el := emit_lit true (hV.add (UnaryFn.const 0)) nilC
  have fp := emit_array hm a (emit_clause el nilF)
  refine mem_FP_of_eq fp fun z => ?_
  unfold block
  generalize List.range (m z) = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,CNF.encode_append,ih,List.map_cons]
    simp only [a,CNF.encode_cons,CNF.encode_nil,List.append_nil]

end
end BarrierRoundTrip.TapeCuts

#print axioms BarrierRoundTrip.TapeCuts.variable_fp
#print axioms BarrierRoundTrip.TapeCuts.switches_fp
#print axioms BarrierRoundTrip.TapeCuts.zero_fp
