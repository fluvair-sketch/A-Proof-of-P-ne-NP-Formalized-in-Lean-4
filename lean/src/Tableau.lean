import LocalCNF

/-!
# Shared tableaux for ordered XOR-AND networks

A table has a distinguished input projection and a satisfying extension of
any input. A known value has one port which reads it on *every* satisfying
assignment. Growing the table preserves all known values, so a gate result
can be used by any number of later wires without copying its computation.
-/

namespace Tableau
open GateSelf LocalCNF

variable {n k o N : ℕ}

private structure Table (n : ℕ) where
  N : ℕ
  cs : List (Rule N)
  ix : Fin n → Fin N
  sizeEq : N = n + cs.length
  total : ∀ x : Vec n, ∃ z : Vec N, All cs z ∧ (fun i => z (ix i)) = x

private def inputs (A : Table n) (z : Vec A.N) : Vec n := fun i => z (A.ix i)

private def Known (A : Table n) (f : Vec n → F) : Prop :=
  ∃ i : Fin A.N, ∀ z : Vec A.N, All A.cs z → z i = f (inputs A z)

private def Grows (A B : Table n) : Prop :=
  ∀ f : Vec n → F, Known A f → Known B f

private def rest (z : Vec (N+1)) : Vec N := fun i => z i.succ

private def shiftRule (c : Rule N) : Rule (N+1) :=
  ⟨c.i.succ, c.j.succ, c.k.succ, c.ok⟩

private theorem all_step (cs : List (Rule N)) (c : Rule (N+1)) (z : Vec (N+1)) :
    All (c :: cs.map shiftRule) z ↔ Holds c z ∧ All cs (rest z) := by
  constructor
  · intro h
    refine ⟨h c (List.mem_cons.mpr (.inl rfl)), ?_⟩
    intro d hd
    exact h (shiftRule d) (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨d, hd, rfl⟩)))
  · rintro ⟨hc, h⟩ d hd
    rcases List.mem_cons.mp hd with he | he
    · subst d
      exact hc
    · obtain ⟨e, he', heq⟩ := List.mem_map.mp he
      subst d
      exact h e he'

/-- Allocate a new head port, shifting all existing ports together. -/
private theorem putRule (A : Table n) (f : Vec n → F) (c : Rule (A.N+1))
    (hc : ∀ z : Vec (A.N+1), All A.cs (rest z) →
      (Holds c z ↔ z 0 = f (inputs A (rest z)))) :
    ∃ B : Table n, Grows A B ∧ B.cs.length = A.cs.length + 1 ∧ Known B f := by
  let B : Table n := {
    N := A.N + 1
    cs := c :: A.cs.map shiftRule
    ix := fun i => (A.ix i).succ
    sizeEq := by
      rw [List.length_cons, List.length_map]
      exact congrArg Nat.succ A.sizeEq
    total := by
      intro x
      obtain ⟨z, hz, hx⟩ := A.total x
      let w := push (f x) z
      have hw : rest w = z := funext fun i => push_succ (f x) z i
      have ho : All A.cs (rest w) := by rw [hw]; exact hz
      have hi : inputs A (rest w) = x := by rw [hw]; exact hx
      refine ⟨w, (all_step A.cs c w).mpr ⟨(hc w ho).mpr ?_, ho⟩, hi⟩
      exact (push_zero (f x) z).trans (congrArg f hi.symm)
  }
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro g ⟨i, hi⟩
    exact ⟨i.succ, fun z hz => hi (rest z) ((all_step A.cs c z).mp hz).2⟩
  · change (c :: A.cs.map shiftRule).length = A.cs.length + 1
    simp
  · refine ⟨0, fun z hz => ?_⟩
    obtain ⟨h, ho⟩ := (all_step A.cs c z).mp hz
    exact (hc z ho).mp h

private theorem putConst (A : Table n) (b : F) :
    ∃ B : Table n, Grows A B ∧ B.cs.length = A.cs.length + 1 ∧
      Known B (fun _ => b) := by
  refine putRule A (fun _ => b) ⟨0, 0, 0, fun _ _ t => decide (t = b)⟩ ?_
  intro z _
  change decide (z 0 = b) = true ↔ z 0 = b
  simp

private theorem putOp (A : Table n) (op : F → F → F) {f g : Vec n → F}
    (hf : Known A f) (hg : Known A g) :
    ∃ B : Table n, Grows A B ∧ B.cs.length = A.cs.length + 1 ∧
      Known B (fun x => op (f x) (g x)) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine putRule A (fun x => op (f x) (g x))
    ⟨i.succ, j.succ, 0, fun a b t => decide (t = op a b)⟩ ?_
  intro z hz
  change decide (z 0 = op (rest z i) (rest z j)) = true ↔
    z 0 = op (f (inputs A (rest z))) (g (inputs A (rest z)))
  simp [hi (rest z) hz, hj (rest z) hz]

/-- One zero accumulator and one ternary update per summand. -/
private theorem putSum (A : Table n) (p : Vec n → Vec k) (a : Vec k)
    (hp : ∀ i, Known A (fun x => p x i)) (s : Finset (Fin k)) :
    ∃ B : Table n, Grows A B ∧ B.cs.length = A.cs.length + (s.card + 1) ∧
      Known B (fun x => ∑ i ∈ s, a i * p x i) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨B, h, e, hzero⟩ := putConst A 0
    exact ⟨B, h, by simpa using e, by simpa using hzero⟩
  | insert i s hi ih =>
    obtain ⟨B, ab, e, hs⟩ := ih
    obtain ⟨D, bd, e', hd⟩ := putOp B (fun v t => a i * v + t) (ab _ (hp i)) hs
    refine ⟨D, fun g hg => bd g (ab g hg), ?_, ?_⟩
    · simp only [e', e, Finset.card_insert_of_notMem hi, Nat.add_assoc]
    · simpa only [Finset.sum_insert hi] using hd

private theorem putWire (A : Table n) (p : Vec n → Vec k) (a : Wire k)
    (hp : ∀ i, Known A (fun x => p x i)) :
    ∃ B : Table n, Grows A B ∧ B.cs.length = A.cs.length + (k + 3) ∧
      Known B (fun x => Wire.eval a (p x)) := by
  obtain ⟨B, ab, e, hone⟩ := putConst A 1
  have hp' : ∀ i : Fin (k+1), Known B (fun x => push 1 (p x) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hone
    | succ j => simpa only [push_succ] using ab _ (hp j)
  obtain ⟨D, bd, e', hd⟩ := putSum B (fun x => push 1 (p x)) a hp' Finset.univ
  refine ⟨D, fun g hg => bd g (ab g hg), ?_, hd⟩
  rw [e', e, Finset.card_univ, Fintype.card_fin]
  omega

/-- Allocate all output wires together, retaining the earlier output ports. -/
private theorem putOutputs (p : Vec n → Vec k) :
    ∀ (out : Fin o → Wire k) (A : Table n), (∀ i, Known A (fun x => p x i)) →
    ∃ B : Table n, Grows A B ∧ B.cs.length = A.cs.length + o * (k + 3) ∧
      ∃ ox : Fin o → Fin B.N, ∀ z : Vec B.N, All B.cs z →
        (fun j => z (ox j)) = (fun j => Wire.eval (out j) (p (inputs B z))) := by
  induction o with
  | zero =>
    intro out A _
    refine ⟨A, fun _ h => h, by simp, Fin.elim0, ?_⟩
    intro z _
    funext i
    exact Fin.elim0 i
  | succ o ih =>
    intro out A hp
    obtain ⟨B, ab, e, hfirst⟩ := putWire A p (out 0) hp
    obtain ⟨D, bd, e', ox, hox⟩ := ih (fun i => out i.succ) B (fun i => ab _ (hp i))
    obtain ⟨u, hu⟩ := bd _ hfirst
    let ports : Fin (o+1) → Fin D.N := Fin.cons u ox
    refine ⟨D, fun g hg => bd g (ab g hg), ?_, ports, ?_⟩
    · rw [e', e, Nat.succ_mul]
      omega
    · intro z hz
      funext i
      cases i using Fin.cases with
      | zero => exact hu z hz
      | succ j => simpa [ports] using congrFun (hox z hz) j

/-- Each AND adds its two affine chains and exactly one product port.
The continuation sees that single port as the new register. -/
private theorem putNet (C : Net o k) :
    ∀ (A : Table n) (p : Vec n → Vec k), (∀ i, Known A (fun x => p x i)) →
    ∃ B : Table n,
      B.cs.length ≤ A.cs.length + o * (k + C.cost + 3) + C.cost * (2 * (k + C.cost + 3) + 1) ∧
      ∃ ox : Fin o → Fin B.N, ∀ z : Vec B.N, All B.cs z →
        (fun j => z (ox j)) = C.run (p (inputs B z)) := by
  induction C with
  | @done k out =>
    intro A p hp
    obtain ⟨B, _, e, ox, hox⟩ := putOutputs p out A hp
    refine ⟨B, ?_, ox, hox⟩
    simp [Net.cost, e]
  | @gate k l r more ih =>
    intro A p hp
    obtain ⟨B, ab, e₁, hl⟩ := putWire A p l hp
    obtain ⟨D, bd, e₂, hr⟩ := putWire B p r (fun i => ab _ (hp i))
    obtain ⟨E, de, e₃, hprod⟩ := putOp D (· * ·) (bd _ hl) hr
    let q (x : Vec n) := push (Wire.eval l (p x) * Wire.eval r (p x)) (p x)
    have hq : ∀ i : Fin (k+1), Known E (fun x => q x i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hprod
      | succ j => simpa only [q, push_succ] using de _ (bd _ (ab _ (hp j)))
    obtain ⟨T, ht, ox, hox⟩ := ih E q hq
    refine ⟨T, ?_, ox, hox⟩
    simp only [Net.cost]
    rw [show k + (more.cost + 1) + 3 = k + 1 + more.cost + 3 by omega,
      Nat.add_mul more.cost 1, one_mul]
    omega

/-- Besides the port specification, the construction has one fresh variable
per rule and a quadratic bound in the input, output and gate counts. -/
theorem represents_bounded (C : Net o n) :
    ∃ (N : ℕ) (cs : List (LocalCNF.Rule N)) (ix : Fin n → Fin N) (ox : Fin o → Fin N),
      N = n + cs.length ∧
      cs.length ≤ o * (n + C.cost + 3) + C.cost * (2 * (n + C.cost + 3) + 1) ∧
      (∀ z : Vec N, LocalCNF.All cs z → (fun j => z (ox j)) = C.run (fun j => z (ix j))) ∧
      (∀ x : Vec n, ∃ z : Vec N, LocalCNF.All cs z ∧ (fun j => z (ix j)) = x) := by
  let A : Table n := {
    N := n
    cs := []
    ix := id
    sizeEq := rfl
    total := by
      intro x
      refine ⟨x, ?_, rfl⟩
      intro c hc
      cases hc
  }
  have hp : ∀ i : Fin n, Known A (fun x => x i) := fun i => ⟨i, fun _ _ => rfl⟩
  obtain ⟨B, h, ox, hox⟩ := putNet C A (fun x => x) hp
  refine ⟨B.N, B.cs, B.ix, ox, B.sizeEq, ?_, hox, B.total⟩
  simpa only [A, List.length_nil, Nat.zero_add] using h

/-- The projection of satisfying assignments to the external ports is exactly
 the graph of the network, including networks with no inputs or outputs. -/
theorem represents {o n : ℕ} (C : Net o n) :
    ∃ (N : ℕ) (cs : List (LocalCNF.Rule N)) (ix : Fin n → Fin N) (ox : Fin o → Fin N),
      (∀ z : Vec N, LocalCNF.All cs z → (fun j => z (ox j)) = C.run (fun j => z (ix j))) ∧
      (∀ x : Vec n, ∃ z : Vec N, LocalCNF.All cs z ∧ (fun j => z (ix j)) = x) := by
  obtain ⟨N, cs, ix, ox, _, _, hs, ht⟩ := represents_bounded C
  exact ⟨N, cs, ix, ox, hs, ht⟩

end Tableau
