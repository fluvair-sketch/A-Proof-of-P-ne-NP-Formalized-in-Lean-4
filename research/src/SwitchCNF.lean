import RealQuery

/-! # A witness-prefix switch for a two-output network

The selector occupies SAT variable zero, outside the network input ports.
Both prefixes refer to the same encoded 3CNF.
-/

namespace SolverImage
open GateSelf
open PNP.PrefixLanguage (Word Live)
open LocalCNF (Rule All Holds formula encode decode)

private theorem read_back {N : ℕ} (z : Vec N) :
    decode N (List.ofFn fun i => decide (z i = 1)) = z := by
  have bit : ∀ a : F, (if decide (a = 1) then (1 : F) else 0) = a := by decide
  funext i
  have hi : i.val < (List.ofFn fun j => decide (z j = 1)).length := by
    rw [List.length_ofFn]
    exact i.isLt
  simp only [decode, Complexity.SAT.Assignment.get, List.getElem?_eq_getElem hi,
    List.getElem_ofFn]
  exact bit (z i)

/-- Keep the actual first bit of the complete assignment, not just satisfiability. -/
private theorem live_head {N : ℕ} (cs : List (Rule (N+1))) (z : Vec (N+1))
    (hz : All cs z) : Live (encode cs) [decide (z 0 = 1)] := by
  refine ⟨List.ofFn (fun i => decide (z i = 1)), ?_, ?_⟩
  · refine ⟨⟨formula cs, rfl, ?_, ?_⟩,
      (Complexity.SAT.ThreeSAT.Syntax.encode_mem_language_iff (formula cs)).2
        (LocalCNF.formula_is3CNF cs)⟩
    · rw [List.length_ofFn]
      exact Nat.le.step (LocalCNF.length_encode cs)
    · rw [LocalCNF.eval_formula, read_back]
      exact hz
  · rw [List.ofFn_succ]
    exact ⟨List.ofFn (fun i : Fin N => decide (z i.succ = 1)), rfl⟩

private def shiftRule {N : ℕ} (c : Rule N) : Rule (N+1) :=
  ⟨c.i.succ, c.j.succ, c.k.succ, c.ok⟩

private def board {N : ℕ} (cs : List (Rule N)) (ox : Fin 2 → Fin N) : List (Rule (N+1)) :=
  ⟨0, (ox 0).succ, (ox 1).succ, fun b u v => decide (b = 1 ∨ (u = 1 ∧ v ≠ 1))⟩ ::
    cs.map shiftRule

private theorem board_iff {N : ℕ} (cs : List (Rule N)) (ox : Fin 2 → Fin N) (z : Vec (N+1)) :
    All (board cs ox) z ↔
      (z 0 = 1 ∨ (z (ox 0).succ = 1 ∧ z (ox 1).succ ≠ 1)) ∧ All cs (fun i => z i.succ) := by
  have shifted : All (cs.map shiftRule) z ↔ All cs (fun i => z i.succ) := by
    constructor
    · intro h c hc
      exact h (shiftRule c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · intro h d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact h c hc
  rw [← shifted]
  simp only [board, All, List.mem_cons, forall_eq_or_imp, Holds, decide_eq_true_eq]

/-- The true branch always extends. The false branch tests the two output ports. -/
theorem switch {n : ℕ} (C : Net 2 n) :
    ∃ x : Word, Live x [true] ∧ (Live x [false] ↔ ∃ v, C.run v 0 = 1 ∧ C.run v 1 ≠ 1) := by
  obtain ⟨N, cs, ix, ox, hs, ht⟩ := Tableau.represents C
  have extend (b : F) (z : Vec N) (hz : All cs z)
      (hb : b = 1 ∨ (z (ox 0) = 1 ∧ z (ox 1) ≠ 1)) :
      Live (encode (board cs ox)) [decide (b = 1)] := by
    refine live_head (board cs ox) (push b z) ?_
    rw [board_iff]
    simp only [push_zero, push_succ]
    exact ⟨hb, hz⟩
  refine ⟨encode (board cs ox), ?_, ?_⟩
  · obtain ⟨z, hz, _⟩ := ht (fun _ => 0)
    simpa using extend 1 z hz (Or.inl rfl)
  · constructor
    · rintro ⟨w, hw, tail, rfl⟩
      let z := decode (N+1) ([false] ++ tail)
      let old : Vec N := fun i => z i.succ
      obtain ⟨out, legal⟩ := (board_iff cs ox z).mp (LocalCNF.sound (board cs ox) _ hw)
      have off : z 0 ≠ 1 := by
        change (0 : F) ≠ 1
        exact zero_ne_one
      refine ⟨fun j => old (ix j), ?_⟩
      rw [← hs old legal]
      exact out.resolve_left off
    · rintro ⟨v, hv⟩
      obtain ⟨z, hz, inputs⟩ := ht v
      rw [← inputs, ← hs z hz] at hv
      simpa using extend 0 z hz (Or.inr hv)

/-- Split the network input into an instance and its original verification witness. -/
theorem bypass_board {n o k : ℕ} (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k) :
    ∃ x : Word, Live x [true] ∧ (Live x [false] ↔ ∃ v, s.Fails (Site.verified V) a v) := by
  obtain ⟨x, hx, test⟩ := switch (s.counterNet V a)
  refine ⟨x, hx, test.trans ?_⟩
  constructor
  · rintro ⟨u, hu⟩
    let v : Vec n := fun i => u (Fin.castAdd o i)
    let w : Vec o := fun j => u (Fin.natAdd n j)
    have join : Fin.append v w = u := Fin.append_castAdd_natAdd (f := u)
    refine ⟨v, (s.counter_iff V a v).mpr ⟨w, ?_⟩⟩
    dsimp only
    rw [join]
    exact hu
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := (s.counter_iff V a v).mp hv
    exact ⟨Fin.append v w, hw⟩

end SolverImage
