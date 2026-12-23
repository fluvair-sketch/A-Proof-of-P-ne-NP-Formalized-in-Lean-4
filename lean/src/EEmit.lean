import EFormula

/-! The six-port generator takes just the paired query and its public
role. No witness, branch value or validity decision enters this map. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (emit_lit emit_clause emit_array)
open LivePairs FixedTests SixPorts
open scoped Classical
noncomputable section

variable {L i : Bits → ℕ}

theorem width_poly (l : UnaryFn L) : UnaryFn (fun z => width (L z)) :=
  (UnaryFn.const 8).mul ((UnaryFn.const 2).add ((UnaryFn.const 3).mul l))
theorem shift_poly (l : UnaryFn L) : UnaryFn (fun z => offset (L z)) :=
  (width_poly l).add (UnaryFn.const 2)
theorem lane_poly (l : UnaryFn L) (t : UnaryFn i) (j : ℕ) :
    UnaryFn (fun z => lane (L z) (i z) j) :=
  ((UnaryFn.const 8).mul ((UnaryFn.const 2).add (((UnaryFn.const j).mul l).add t))).add (UnaryFn.const 4)

theorem controls_poly (l : UnaryFn L) :
    (fun z => (controls (L z)).encode) ∈ FP := by
  have nilC : (fun _ : Bits => Clause.encode []) ∈ FP := constFn_mem_FP _
  have nilF : (fun _ : Bits => CNF.encode []) ∈ FP := constFn_mem_FP _
  have w := width_poly l
  have end' := w.add (UnaryFn.const 1)
  have stop := emit_lit true end' (emit_lit true end' (emit_lit true end' nilC))
  have low := emit_lit false (UnaryFn.const (slot 0)) (emit_lit false w (emit_lit false w nilC))
  have high := emit_lit false (UnaryFn.const (slot 1)) (emit_lit true w (emit_lit true w nilC))
  have front : (fun z => (require (L z)).encode) ∈ FP :=
    emit_clause stop (emit_clause low (emit_clause high nilF))
  have x := UnaryFn.index.add (shift_poly l.lift)
  have zero := emit_lit false (lane_poly l.lift UnaryFn.index 0)
    (emit_lit false x (emit_lit false x nilC))
  have one := emit_lit false (lane_poly l.lift UnaryFn.index 1)
    (emit_lit true x (emit_lit true x nilC))
  have next := lane_poly l.lift UnaryFn.index 2
  have p := emit_lit false next (emit_lit false x (emit_lit true w.lift nilC))
  have q := emit_lit false next (emit_lit true x (emit_lit false w.lift nilC))
  have rows := emit_array l (fun z => rule (L z))
    (emit_clause zero (emit_clause one (emit_clause p (emit_clause q nilF))))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP front rows) fun z => ?_
  exact (CNF.encode_append _ _).symm

theorem limit_poly {x : Bits → Bits} (h : x∈FP) : UnaryFn (fun z => limit (x z)) :=
  (UnaryFn.length h).add (UnaryFn.const 1)

theorem paper_poly : paper∈FP := by
  have l := limit_poly id_mem_FP
  have m : mainWord∈FP := Cobham.appendFn_mem_FP (controls_poly l)
    (CodeWindows.shift_fp (shift_poly l) id_mem_FP)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP m m) (constFn_mem_FP clasp.encode)

theorem row_poly (l : UnaryFn L) (f : Bits → ℕ → Bool)
    (bit : FPPred (fun z => f (pairFst z) (pairSnd z).length=true)) :
    (fun z => pack (row (L z) (f z)))∈FP := by
  have em := bit.ite_mem_FP (constFn_mem_FP (tile true)) (constFn_mem_FP (tile false))
  refine mem_FP_of_eq (flatMap_range_mem_FP em l.mem_FP) fun z => ?_
  simp only [pack,row,List.flatMap_map,Function.comp_apply,pairFst_pair,pairSnd_pair,
    List.length_replicate]
  apply congrArg (fun g : ℕ → Bits => (List.range (L z)).flatMap g)
  funext j
  cases f z j <;> rfl

theorem head_poly (a : Role) (l : UnaryFn L) {p : Bits → Bits} (h : p∈FP) :
    (fun z => head a (L z) (p z))∈FP := by
  have val : FPPred (fun z => Assignment.get (p (pairFst z)) (pairSnd z).length=true) :=
    FPPred.getBit (mem_FP_comp pairFst_mem_FP h) UnaryFn.index
  have bound := FPPred.lt UnaryFn.index (UnaryFn.length h).lift
  have first := row_poly l (fun z => mark false (p z))
    ((bound.and val.not).of_iff (fun z => by simp [mark]))
  have second := row_poly l (fun z => mark true (p z))
    ((bound.and val).of_iff (fun z => by simp [mark]))
  have last := row_poly l (fun z => turn (p z))
    ((FPPred.eq UnaryFn.index (UnaryFn.length h).lift).of_iff (fun z => by simp [turn]))
  have full := Cobham.appendFn_mem_FP (constFn_mem_FP (pack [role a false,role a true]))
    (Cobham.appendFn_mem_FP first (Cobham.appendFn_mem_FP second last))
  refine mem_FP_of_eq full (fun z => ?_)
  simp only [head,flags,pack,List.flatMap_append]

theorem uniform (a : Role) : ∃ f∈FP, ∀ q, packed (stage a q)=f (packed q) := by
  have first := mem_FP_comp pairFst_mem_FP paper_poly
  have last := head_poly a (limit_poly pairFst_mem_FP) pairSnd_mem_FP
  refine ⟨_,mem_FP_pair first last,fun q => ?_⟩
  simp only [packed,stage,Function.comp_apply,pairFst_pair,pairSnd_pair]
end
end KnotRoundTrip.Next.Ports
