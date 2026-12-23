import ScopeIdempotent

/-! Uniform reverse printing including the unary variable names in the actual three-literal encoding. Only the current board is supplied. No collapse assumption is used. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open BarrierRoundTrip
open Elevator.Middle (col col_fp write_lit asks)
variable {f : W → W} {a b : W → ℕ}
theorem slots_fp (p : UnaryFn a) : UnaryFn (fun z => slots (a z)) := by
  have r := (UnaryFn.const 2).mul p
  exact r.mul (r.mul r)
theorem volume_fp (p : UnaryFn a) : UnaryFn (fun z => volume (a z)) :=
  (UnaryFn.const 2).mul (slots_fp p)
theorem read_fp : UnaryFn readWidth := by
  have h := FPPred.le (volume_fp (UnaryFn.index.add (UnaryFn.const 1)))
    (Overall.size_fp.comp pairFst_mem_FP)
  exact (Overall.size_fp.count h).of_eq (fun z => by
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,readWidth])
structure Token (u : W → ℕ × Bool) : Prop where
  value : UnaryFn (fun z => (u z).1)
  flag : FPPred (fun z => (u z).2=true)
theorem decoded_fp (h : UnaryFn a) : Token (fun z => decode (a z)) :=
  ⟨h.div (UnaryFn.const 2),(FPPred.eq (h.mod (UnaryFn.const 2))
    (UnaryFn.const 1)).of_iff (fun _ => decide_eq_true_iff.symm)⟩
theorem opposite {u : W → ℕ × Bool} (k : Token u) :
    Token (fun z => ((u z).1,!(u z).2)) :=
  ⟨k.value,k.flag.not.of_iff (fun _ => by simp)⟩
theorem questions (p : UnaryFn a) (q : UnaryFn b) :
    Token (fun z => (ask (a z) (b z)).1) ∧
    Token (fun z => (ask (a z) (b z)).2.1) ∧
    Token (fun z => (ask (a z) (b z)).2.2) := by
  have d := (UnaryFn.const 2).mul p
  exact ⟨decoded_fp (q.mod d),opposite (decoded_fp ((q.div d).mod d)),
    decoded_fp ((q.div d).div d)⟩
theorem lost (p : f∈FP) (k : UnaryFn a) :
    FPPred (fun z => Overall.observed (f z) (a z) true) := by
  have h := FPPred.getBit (mem_FP_comp p (col_fp true)) k
  exact h.not.of_iff (fun z => by simp [Overall.observed,Assignment.get])
theorem unit_fp (p : f∈FP) (q : UnaryFn b) :
    (fun z => (piece (f z) (b z)).encode)∈FP := by
  obtain ⟨u,v,w⟩ := questions (read_fp.comp p) q
  have t : (fun z => Clause.encode (deny (ask (readWidth (f z)) (b z))))∈FP := by
    have start : (fun _ : W => Clause.encode [])∈FP := constFn_mem_FP _
    exact write_lit u.value (opposite u).flag
      (write_lit v.value (opposite v).flag (write_lit w.value (opposite w).flag start))
  have k := lost p (((UnaryFn.const 2).mul q).add (UnaryFn.const 1))
  have stop : (fun _ : W => CNF.encode [])∈FP := constFn_mem_FP _
  refine mem_FP_of_eq (k.ite_mem_FP stop (TapeCuts.emit_clause t stop)) ?_
  intro z
  simp only [piece]
  split <;> rfl

theorem asks_fp : FPPred asks := exists_decisionFn_of_mem_P Elevator.Middle.in_P
theorem print_fp : (fun z => (back z).encode)∈FP := by
  have t := TapeCuts.emit_array (slots_fp read_fp) piece (unit_fp pairFst_mem_FP UnaryFn.index)
  refine mem_FP_of_eq (asks_fp.ite_mem_FP t (constFn_mem_FP impossible.encode)) fun z => ?_
  rw [back];split <;> rfl

end
end KnotRoundTrip.Next.Scope
