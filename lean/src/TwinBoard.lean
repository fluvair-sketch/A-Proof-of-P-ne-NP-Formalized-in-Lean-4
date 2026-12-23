import Protected

/-!
# Two native witness tests on one exact 3CNF

The first bit selects the verifier. The next two bits fix the unused tag and
select the tested branch of the native board. The private input is still a
candidate witness: the finite graph is built pointwise, not from the answers
to the two existential queries. No size or running-time bound is asserted.
-/

namespace TwinBoard
open GateSelf

structure Chart where
  x : List Bool
  p : Bool → List Bool

def query (c : Chart) (b : Bool) : LivePairs.Query := (c.x, c.p b)

def Polar (c : Chart) (a : Bool) := ∀ b, LivePairs.yes (query c b) ↔ b = a

def Tagged (c : Chart) := ∀ b, (c.p b)[0]?.getD false = b

theorem disjoint {c d : Chart} {a : Bool} (x : Polar c a) (y : Polar d (!a))
    (shared : c.p = d.p) : c.x ≠ d.x := by
  intro e
  have same : query c a = query d a := Prod.ext e (congrFun shared a)
  have live := (x a).mpr rfl
  rw [same] at live
  have ne : ∀ b : Bool, b ≠ (!b) := by decide
  exact ne a ((y a).mp live)

/-- These addresses do not depend on either verifier or its input width. -/
def pins (b : Bool) : List Bool := [b, false, false]

theorem pins_length (b : Bool) : (pins b).length = 3 := rfl

theorem pins_tagged (x : List Bool) : Tagged ⟨x, pins⟩ := fun _ => rfl

private def bit (b : Bool) : F := if b then 1 else 0

private theorem read_bit (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> rfl

private theorem pin_addr (b : Bool) :
    NativeSelector.addr (fun _ : Fin 1 => bit b) false = pins b := by
  rw [NativeSelector.addr_bits]
  cases b <;> rfl

/-- Only the selector is public. The shared network reads the remaining
ports as a witness for the verifier chosen by that selector. -/
private theorem compile_test_encoded {n : ℕ} (V : Bool → Vec n → F) :
    ∃ (M : ℕ) (rs : List (LocalCNF.Rule M)), (LocalCNF.formula rs).Is3CNF ∧
      ∀ b, LivePairs.yes (LocalCNF.encode rs, pins b) ↔ ∃ w : Vec n, V b w = 1 := by
  let test : Vec (1 + n) → F := fun u =>
    V (decide (u (Fin.castAdd n (0 : Fin 1)) = 1)) (fun i => u (Fin.natAdd 1 i))
  obtain ⟨C, hC, _⟩ := min_graph test
  have selected (b : Bool) (w : Vec n) :
      C.run (Fin.append (fun _ : Fin 1 => bit b) w) 0 = V b w := by
    rw [hC (Fin.append (fun _ : Fin 1 => bit b) w)]
    simp only [test, Fin.append_left, Fin.append_right, read_bit]
  obtain ⟨M, rs, h3, h⟩ := NativeSelector.lift_encoded (r := 1) (n := n) C
  refine ⟨M, rs, h3, ?_⟩
  intro b
  have side := h (fun _ : Fin 1 => bit b) false
  rw [pin_addr] at side
  refine side.trans (exists_congr fun w => ?_)
  rw [selected]

theorem compile_pair_encoded {n : ℕ} (C : Bool → Net 1 n) :
    ∃ (M : ℕ) (rs : List (LocalCNF.Rule M)), (LocalCNF.formula rs).Is3CNF ∧
      ∀ b, LivePairs.yes (LocalCNF.encode rs, pins b) ↔
        ∃ w : Vec n, (C b).run w 0 = 1 :=
  compile_test_encoded (n := n) (fun b w => (C b).run w 0)

theorem compile_pair {n : ℕ} (C : Bool → GateSelf.Net 1 n) :
    ∃ c : Chart, (∀ b, (c.p b)[0]?.getD false = b) ∧
      (∀ b, LivePairs.yes (query c b) ↔ ∃ w : GateSelf.Vec n, (C b).run w 0 = 1) := by
  obtain ⟨_, rs, _, h⟩ := compile_pair_encoded C
  exact ⟨⟨LocalCNF.encode rs, pins⟩, pins_tagged (LocalCNF.encode rs), h⟩

open Complexity.SAT

/-- An executable check of one proposed extension, including exact syntax.
Malformed formula words are rejected before evaluating any clauses. -/
def witnessCheck (q : LivePairs.Query) (w : List Bool) : Bool :=
  match CNF.decode3? q.1 with
  | none => false
  | some f => decide (q.2 = w.take q.2.length ∧ w.length ≤ q.1.length + 1 ∧
      CNF.eval w f = true)

theorem witnessCheck_iff (q : LivePairs.Query) (w : List Bool) :
    witnessCheck q w = true ↔ ThreeSAT.Witness q.1 w ∧ q.2 <+: w := by
  constructor
  · intro h
    cases hd : CNF.decode3? q.1 with
    | none => simp [witnessCheck, hd] at h
    | some f =>
      simp only [witnessCheck, hd, decide_eq_true_eq] at h
      obtain ⟨he, h3⟩ := CNF.decode3?_sound hd
      refine ⟨⟨⟨f, he, h.2⟩, ?_⟩, List.prefix_iff_eq_take.mpr h.1⟩
      rw [he]
      exact (ThreeSAT.Syntax.encode_mem_language_iff f).mpr h3
  · rintro ⟨⟨⟨f, he, hw, hv⟩, hs⟩, hp⟩
    rw [he] at hs
    have hd : CNF.decode3? q.1 = some f := CNF.decode3?_eq_some_iff.mpr
      ⟨he, (ThreeSAT.Syntax.encode_mem_language_iff f).mp hs⟩
    simp only [witnessCheck, hd, decide_eq_true_eq]
    exact ⟨List.prefix_iff_eq_take.mp hp, hw, hv⟩

private theorem mask_full {n : ℕ} (w : List Bool) (hw : w.length = n) :
    ∃ v : Vec n, SolverImage.mask v = w := by
  subst n
  let v : Vec w.length := fun i => bit (w.get i)
  have hv : (fun i => decide (v i = 1)) = w.get := funext fun i => read_bit (w.get i)
  exact ⟨v, by rw [SolverImage.mask, hv, List.ofFn_get]⟩

/-- Pad a short witness to the native length bound with default bits. Any
extra ports needed by the other verifier lie outside the checked segment. -/
private theorem check_exists {n : ℕ} (q : LivePairs.Query) (bound : q.1.length + 1 ≤ n) :
    (∃ v : Vec n, witnessCheck q ((SolverImage.mask v).take (q.1.length + 1)) = true) ↔
      LivePairs.yes q := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨_, (witnessCheck_iff _ _).mp h⟩
  · rintro ⟨w, hw, hp⟩
    have len := ThreeSAT.witness_length_le q.1 w hw
    let pad := List.replicate (q.1.length + 1 - w.length) false
    let z := w ++ pad
    have hz : z.length = q.1.length + 1 := by
      simp only [z, pad, List.length_append, List.length_replicate]
      omega
    obtain ⟨v, hv⟩ := mask_full (n := n) (z ++ List.replicate (n - z.length) false) (by
      simp only [List.length_append, List.length_replicate]
      omega)
    refine ⟨v, ?_⟩
    rw [hv, List.take_left' hz, witnessCheck_iff]
    obtain ⟨⟨f, he, _, hvf⟩, hs⟩ := hw
    refine ⟨⟨⟨f, he, hz.le, ?_⟩, hs⟩, ?_⟩
    · exact (CNF.eval_append_replicate_false w (q.1.length + 1 - w.length) f).trans hvf
    · obtain ⟨s, hsp⟩ := hp
      refine ⟨s ++ pad, ?_⟩
      rw [← List.append_assoc, hsp]

/-- Two arbitrary native queries, including malformed ones, share a single
encoded exact 3CNF. Neither source query is assumed to have a witness. -/
theorem compile_queries_encoded (Q : Bool → LivePairs.Query) :
    ∃ (M : ℕ) (rs : List (LocalCNF.Rule M)), (LocalCNF.formula rs).Is3CNF ∧
      ∀ b, LivePairs.yes (LocalCNF.encode rs, pins b) ↔ LivePairs.yes (Q b) := by
  let n := max ((Q false).1.length + 1) ((Q true).1.length + 1)
  have bound (b : Bool) : (Q b).1.length + 1 ≤ n := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  let V : Bool → Vec n → F := fun b v =>
    bit (witnessCheck (Q b) ((SolverImage.mask v).take ((Q b).1.length + 1)))
  obtain ⟨M, rs, h3, h⟩ := compile_test_encoded V
  refine ⟨M, rs, h3, ?_⟩
  intro b
  refine (h b).trans ?_
  have hb (t : Bool) : bit t = 1 ↔ t = true := by cases t <;> simp [bit]
  simp only [V, hb]
  exact check_exists (Q b) (bound b)

theorem compile_live (x p y q : List Bool) :
    ∃ c : Chart, c.p = pins ∧
      (LivePairs.yes (query c false) ↔ LivePairs.yes (x, p)) ∧
      (LivePairs.yes (query c true) ↔ LivePairs.yes (y, q)) := by
  obtain ⟨_, rs, _, h⟩ := compile_queries_encoded (fun b => if b then (y, q) else (x, p))
  exact ⟨⟨LocalCNF.encode rs, pins⟩, rfl, h false, h true⟩

end TwinBoard
