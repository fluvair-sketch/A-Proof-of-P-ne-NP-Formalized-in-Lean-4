import CircuitCore

/-! # Exact-width 3SAT encoding of local three-wire constraints -/

namespace LocalCNF
open GateSelf
open Complexity.SAT

abbrev Assignment (N : Nat) := Vec N

structure Rule (N : Nat) where
  i : Fin N
  j : Fin N
  k : Fin N
  ok : F → F → F → Bool

def Holds {N} (c : Rule N) (x : Vec N) := c.ok (x c.i) (x c.j) (x c.k) = true

def All {N} (cs : List (Rule N)) (x : Vec N) := ∀ c ∈ cs, Holds c x

private def bit (b : Bool) : F := if b then 1 else 0

/-- Missing witness bits have exactly the SAT evaluator's default value. -/
def decode (N : Nat) (w : List Bool) : Vec N :=
  fun i => bit (Complexity.SAT.Assignment.get w i.val)

private abbrev Corner := Bool × Bool × Bool

private def corners : List Corner :=
  [(false, false, false), (false, false, true),
   (false, true, false),  (false, true, true),
   (true, false, false),  (true, false, true),
   (true, true, false),   (true, true, true)]

private def accepts {N} (c : Rule N) (p : Corner) : Bool :=
  c.ok (bit p.1) (bit p.2.1) (bit p.2.2)

/-- This clause forbids just the specified triple, even if indices coincide. -/
private def block {N} (c : Rule N) (p : Corner) : Clause :=
  [⟨!p.1, c.i.val⟩, ⟨!p.2.1, c.j.val⟩, ⟨!p.2.2, c.k.val⟩]

private def clauses {N} (c : Rule N) : CNF :=
  (corners.filter (fun p => !accepts c p)).map (block c)

private def tautology (i : Nat) : Clause := [⟨true, i⟩, ⟨false, i⟩, ⟨true, i⟩]

/-- Mention all wires so the full assignment fits the verifier's length bound. -/
def formula {N} (cs : List (Rule N)) : CNF :=
  (List.range N).map tautology ++ cs.flatMap clauses

def encode {N} (cs : List (Rule N)) : List Bool := CNF.encode (formula cs)

private def row {N} (c : Rule N) (w : List Bool) : Corner :=
  (Complexity.SAT.Assignment.get w c.i.val, Complexity.SAT.Assignment.get w c.j.val,
   Complexity.SAT.Assignment.get w c.k.val)

private theorem mem_corners (p : Corner) : p ∈ corners := by
  rcases p with ⟨a, b, d⟩
  cases a <;> cases b <;> cases d <;> decide

private theorem true_iff_not_false : ∀ b : Bool, b = true ↔ ¬ b = false := by decide

private theorem eval_block {N} (c : Rule N) (w : List Bool) (p : Corner) :
    Clause.eval w (block c p) = true ↔ row c w ≠ p := by
  have miss : ∀ a b : Bool, (a == !b) = false ↔ a = b := by decide
  rcases p with ⟨a, b, d⟩
  rw [true_iff_not_false]
  simp only [block, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Lit.eval, Bool.or_eq_false_iff, miss, row, ne_eq, Prod.mk.injEq]

private theorem eval_clauses {N} (c : Rule N) (w : List Bool) :
    CNF.eval w (clauses c) = true ↔ Holds c (decode N w) := by
  simp only [clauses, CNF.eval, List.all_map, List.all_eq_true, Function.comp_apply,
    eval_block, List.mem_filter, Bool.not_eq_true']
  change (∀ p, p ∈ corners ∧ accepts c p = false → row c w ≠ p) ↔ accepts c (row c w) = true
  constructor
  · intro h
    exact (true_iff_not_false _).mpr fun bad => h _ ⟨mem_corners _, bad⟩ rfl
  · rintro h p ⟨_, hp⟩ rfl
    exact Bool.false_ne_true (hp.symm.trans h)

private theorem eval_tautology (w : List Bool) (i : Nat) :
    Clause.eval w (tautology i) = true := by
  simp only [tautology, Clause.eval, List.any_cons, List.any_nil, Lit.eval]
  cases Complexity.SAT.Assignment.get w i <;> rfl

/-- Semantic equivalence for arbitrary witnesses, including short ones. -/
theorem eval_formula {N} (cs : List (Rule N)) (w : List Bool) :
    CNF.eval w (formula cs) = true ↔ All cs (decode N w) := by
  have pad : CNF.eval w ((List.range N).map tautology) = true := by
    simp only [CNF.eval, List.all_map, List.all_eq_true, Function.comp_apply]
    exact fun i _ => eval_tautology w i
  have flat : CNF.eval w (cs.flatMap clauses) = cs.all (fun c => CNF.eval w (clauses c)) := by
    simp [CNF.eval, List.all_flatMap]
  rw [formula, CNF.eval_append, pad, Bool.true_and, flat, List.all_eq_true]
  simp only [eval_clauses, All]

theorem formula_is3CNF {N} (cs : List (Rule N)) : (formula cs).Is3CNF := by
  intro d hd
  simp only [formula, List.mem_append, List.mem_map, List.mem_flatMap, clauses] at hd
  rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem length_encode {N} (cs : List (Rule N)) : N ≤ (encode cs).length := by
  have lower (f : CNF) : f.length ≤ (CNF.encode f).length := by
    induction f with
    | nil => exact Nat.le_refl 0
    | cons d ds ih =>
      simp only [CNF.encode_cons, List.length_append, List.length_cons, List.length_nil]
      omega
  refine le_trans ?_ (lower (formula cs))
  rw [formula, List.length_append, List.length_map, List.length_range]
  exact Nat.le_add_right _ _

private theorem decode_ofFn {N} (x : Vec N) :
    decode N (List.ofFn fun i => decide (x i = 1)) = x := by
  have hb : ∀ z : F, bit (decide (z = 1)) = z := by decide
  funext i
  have hi : i.val < (List.ofFn fun j => decide (x j = 1)).length := by
    rw [List.length_ofFn]
    exact i.isLt
  simp only [decode, Complexity.SAT.Assignment.get, List.getElem?_eq_getElem hi,
    List.getElem_ofFn]
  exact hb (x i)

theorem sound {N} (cs : List (Rule N)) (w : List Bool)
    (hw : Complexity.SAT.ThreeSAT.Witness (encode cs) w) : All cs (decode N w) := by
  obtain ⟨g, hg, _, heval⟩ := hw.1
  have heq : formula cs = g := CNF.encode_injective hg
  subst g
  exact (eval_formula cs w).mp heval

theorem complete {N} (cs : List (Rule N)) (x : Vec N) (hx : All cs x) :
    ∃ w, Complexity.SAT.ThreeSAT.Witness (encode cs) w := by
  refine ⟨List.ofFn (fun i => decide (x i = 1)), ⟨formula cs, rfl, ?_, ?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff (formula cs)).2 (formula_is3CNF cs)⟩
  · rw [List.length_ofFn]
    exact Nat.le.step (length_encode cs)
  · rw [eval_formula, decode_ofFn]
    exact hx

end LocalCNF
