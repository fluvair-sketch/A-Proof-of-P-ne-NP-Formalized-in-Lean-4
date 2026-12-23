import OwnVerifier

/-! A mask is part of the input, not a parameter selecting a circuit. -/
namespace SolverImage
open GateSelf

private theorem evalSum {n : ℕ} (u v : Wire n) (x : Vec n) :
    Wire.eval (u + v) x = Wire.eval u x + Wire.eval v x := by
  simp only [Wire.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Accumulate one product per gate. The other wires pass through to the
continuation, which receives the affine accumulator as its first register. -/
private theorem feedDot {n m d o : ℕ} (c : Wire n) (u v : Fin m → Wire n)
    (p : Fin d → Wire n) (D : Net o (d+1)) :
    ∃ C : Net o n, C.cost = D.cost + m ∧ ∀ x : Vec n,
      C.run x = D.run (push (Wire.eval c x + ∑ i, Wire.eval (u i) x * Wire.eval (v i) x)
        (fun i => Wire.eval (p i) x)) := by
  induction m generalizing n with
  | zero =>
    refine ⟨D.rewire (Fin.cons c p), Net.cost_rewire D _, ?_⟩
    intro x
    rw [Net.run_rewire]
    apply congrArg D.run
    funext i
    cases i using Fin.cases <;> simp
  | succ m ih =>
    obtain ⟨C, hc, hr⟩ := ih (n := n+1) (Wire.shift c + Net.src 0)
      (fun i => Wire.shift (u i.succ)) (fun i => Wire.shift (v i.succ))
      (fun i => Wire.shift (p i))
    refine ⟨.gate (u 0) (v 0) C, ?_, ?_⟩
    · rw [Net.cost, hc, Nat.add_assoc]
    · intro x
      simp only [Net.run, hr, evalSum, Wire.eval_shift, Net.src_eval, push_zero,
        Fin.sum_univ_succ, add_assoc]

/-- The constant coefficient is already an input bit. Only the remaining
`k` coefficients need AND gates with the corresponding prefix registers. -/
private theorem maskedPost {k : ℕ} (D : Net 1 (k+1)) :
    ∃ E : Net 1 ((k+1)+k), E.cost = D.cost + k ∧ ∀ (a : Wire k) (y : Vec k),
      E.run (Fin.append a y) = D.run (push (Wire.eval a y) y) := by
  let L : Fin (k+1) → Wire ((k+1)+k) := fun i => Net.src (Fin.castAdd k i)
  let R : Fin k → Wire ((k+1)+k) := fun i => Net.src (Fin.natAdd (k+1) i)
  obtain ⟨E, he, hr⟩ := feedDot (L 0) (fun i : Fin k => L i.succ) R R D
  refine ⟨E, he, ?_⟩
  intro a y
  have h : Wire.eval a y = a 0 + ∑ i : Fin k, a i.succ * y i := by
    unfold Wire.eval
    rw [Fin.sum_univ_succ]
    simp only [push_zero, mul_one, push_succ]
  simp only [hr, L, R, Net.src_eval, Fin.append_left, Fin.append_right, h]

private def onData {n o : ℕ} (d : ℕ) (A : Net o n) : Net o (d+n) :=
  A.rewire (fun i => Net.src (Fin.natAdd d i))

private theorem onData_run {d n o : ℕ} (A : Net o n) (a : Vec d) (x : Vec n) :
    (onData d A).run (Fin.append a x) = A.run x := by
  simp only [onData, Net.run_rewire, Net.src_eval, Fin.append_right]

/-- Run the prefix on the data alone and forward the mask beside its registers. -/
private theorem maskedBypass {n k : ℕ} (s : Site n 1 k) :
    ∃ B : Net 1 ((k+1)+n), B.cost = s.pre.len + (s.post.cost + k) ∧
      ∀ (a : Wire k) (x : Vec n), B.run (Fin.append a x) = (s.bypass a).run x := by
  obtain ⟨E, he, hr⟩ := maskedPost s.post
  let P : Net k n := s.pre.plug (.done Net.src)
  let mask : Fin (k+1) → Wire ((k+1)+n) := fun i => Net.src (Fin.castAdd n i)
  refine ⟨(onData (k+1) P).chain mask E, ?_, ?_⟩
  · simp only [Net.chain_cost, onData, Net.cost_rewire, P, Head.cost_plug, Net.cost,
      Nat.add_zero, he]
  · intro a x
    simp only [Net.chain_eval, onData_run, P, Head.run_plug, Net.run, mask,
      Net.src_eval, Fin.append_left, hr, Site.run_bypass, Site.resumeWith]

/-- The first output is constant; `own` supplies the affine equality bit. -/
private theorem compareBits {n : ℕ} (B A : Net 1 n) :
    ∃ C : Net 2 n, C.cost = B.cost + A.cost ∧ ∀ z : Vec n,
      (C.run z 0 = 1 ∧ C.run z 1 ≠ 1 ↔ B.run z 0 ≠ A.run z 0) := by
  let one : Net 1 n := .done (fun _ => Wire.unit 0)
  refine ⟨one.joinBits (B.chain Net.src A.own), ?_, ?_⟩
  · simp only [Net.join_cost, Net.chain_cost, Net.own_cost, one, Net.cost, Nat.zero_add]
  · intro z
    simp only [Net.join_eval, Net.chain_eval, Net.src_eval]
    change (one.run z 0 = 1 ∧ ¬ Site.verified A.own z (B.run z)) ↔ _
    have h : one.run z 0 = 1 := by simp [one, Net.run]
    rw [A.own_spec]
    exact ⟨fun w => w.2, fun w => ⟨h, w⟩⟩

theorem program {n k : ℕ} (s : Site n 1 k) :
    ∃ C : Net 2 ((k+1)+n), C.cost ≤ 2*s.original.cost + k ∧
      ∀ (a : Wire k) (x : Vec n),
        (C.run (Fin.append a x) 0 = 1 ∧ C.run (Fin.append a x) 1 ≠ 1 ↔
          (s.bypass a).run x 0 ≠ s.original.run x 0) := by
  obtain ⟨B, hb, br⟩ := maskedBypass s
  obtain ⟨C, hc, cr⟩ := compareBits B (onData (k+1) s.original)
  refine ⟨C, ?_, ?_⟩
  · simp only [hc, hb, onData, Net.cost_rewire, Site.original, Head.cost_plug, Net.cost]
    omega
  · intro a x
    rw [cr, br, onData_run]

end SolverImage
