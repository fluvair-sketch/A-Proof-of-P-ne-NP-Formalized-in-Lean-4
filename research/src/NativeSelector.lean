import WalshCube
import MaskBoard
import FiniteNet

/-!
# Native selector queries on a single exact 3CNF

The tag occupies a real prefix position, distinct from the board's branch bit.
Both tags select the tested branch. The network ignores the tag and checks a
candidate witness, which is supplied by a completion of the prefix, not by the
caller. The finite graph construction makes no efficiency claim.
-/

namespace NativeSelector
open GateSelf WalshCube SolverImage
open PNP.PrefixLanguage (Word Live)

/-- Pin the tag with the public input and then select the tested branch. -/
def addr {r : ℕ} (v : Vec r) (t : Bool) : Word :=
  mask (Fin.append v (fun _ : Fin 1 => if t then (1 : F) else 0)) ++ [false]

theorem addr_bits {r : ℕ} (v : Vec r) (t : Bool) :
    addr v t = mask v ++ [t, false] := by
  have split {d : ℕ} (a : Vec r) (b : Vec d) : mask (Fin.append a b) = mask a ++ mask b := by
    simp [mask, List.ofFn_add]
  rw [addr, split, List.append_assoc]
  cases t <;> rfl

theorem addr_length {r : ℕ} (v : Vec r) (t : Bool) : (addr v t).length = r + 2 := by
  simp [addr_bits, mask_length]

theorem addr_eq_iff {r : ℕ} {v w : Vec r} {t s : Bool} :
    addr v t = addr w s ↔ v = w ∧ t = s := by
  rw [addr_bits, addr_bits]
  constructor
  · intro h
    have hv : v = w := mask_injective
      (List.append_inj_left h ((mask_length v).trans (mask_length w).symm))
    subst w
    have ht : [t, false] = [s, false] := List.append_cancel_left h
    exact ⟨rfl, (List.cons.inj ht).1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem addr_injective {r : ℕ} :
    Function.Injective (fun p : Vec r × Bool => addr p.1 p.2) := by
  intro p q h
  exact Prod.ext (addr_eq_iff.mp h).1 (addr_eq_iff.mp h).2

/-- Insert an unused port between the public input and the private witness. -/
private def ignoreTag {r n : ℕ} (C : Net 1 (r + n)) : Net 1 (r + 1 + n) :=
  C.rewire (Fin.append
    (fun i : Fin r => Net.src (Fin.castAdd n (Fin.castAdd 1 i)))
    (fun i : Fin n => Net.src (Fin.natAdd (r + 1) i)))

private theorem ignoreTag_run {r n : ℕ} (C : Net 1 (r + n))
    (v : Vec r) (b : Vec 1) (z : Vec n) :
    (ignoreTag C).run (Fin.append (Fin.append v b) z) = C.run (Fin.append v z) := by
  rw [ignoreTag, Net.run_rewire]
  apply congrArg C.run
  funext i
  cases i using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right, Net.src_eval]

/-- The board is built from the verifier before either public input is fixed.
Its unpinned ports still range over all candidate witnesses. -/
theorem lift_encoded {r n : ℕ} (C : Net 1 (r + n)) :
    ∃ (M : ℕ) (rs : List (LocalCNF.Rule M)), (LocalCNF.formula rs).Is3CNF ∧
      ∀ (v : Vec r) (t : Bool), Live (LocalCNF.encode rs) (addr v t) ↔
        ∃ z : Vec n, C.run (Fin.append v z) 0 = 1 := by
  let zero : Net 1 (r + 1 + n) := .done (fun _ => 0)
  have hz (w : Vec (r + 1 + n)) : zero.run w 0 = 0 := by
    simp [zero, Net.run, Wire.eval]
  obtain ⟨M, rs, _, _, hs⟩ :=
    one_board_bounded (d := r + 1) (n := n) ((ignoreTag C).joinBits zero)
  refine ⟨M, rs, LocalCNF.formula_is3CNF rs, ?_⟩
  intro v t
  let b : Vec 1 := fun _ => if t then 1 else 0
  refine (hs (Fin.append v b)).2.trans (exists_congr fun z => ?_)
  rw [Net.join_eval]
  change ((ignoreTag C).run (Fin.append (Fin.append v b) z) 0 = 1 ∧
    zero.run (Fin.append (Fin.append v b) z) 0 ≠ 1) ↔ _
  rw [ignoreTag_run, hz]
  exact ⟨fun h => h.1, fun h => ⟨h, zero_ne_one⟩⟩

theorem lift {r n : ℕ} (C : Net 1 (r + n)) :
    ∃ x : Word, ∀ (v : Vec r) (t : Bool), Live x (addr v t) ↔
      ∃ z : Vec n, C.run (Fin.append v z) 0 = 1 := by
  obtain ⟨_, rs, _, h⟩ := lift_encoded C
  exact ⟨LocalCNF.encode rs, h⟩

/-- Compile the check on a *pair* `(v, u)`, not the answers to the existential
queries. Liveness itself quantifies over `u` on the same board for all `v, t`. -/
theorem compile_encoded {r : ℕ} (A : Finset (Vec r)) :
    ∃ (M : ℕ) (rs : List (LocalCNF.Rule M)), (LocalCNF.formula rs).Is3CNF ∧
      ∀ (v : Vec r) (t : Bool), Live (LocalCNF.encode rs) (addr v t) ↔ listens A v := by
  classical
  let check : Vec (r + r) → F := fun p =>
    let v : Vec r := fun i => p (Fin.castAdd r i)
    let u : Vec r := fun i => p (Fin.natAdd r i)
    if u ∈ A ∧ WalshCube.dot u v ≠ 0 then 1 else 0
  obtain ⟨C, hC, _⟩ := min_graph check
  obtain ⟨M, rs, h3, h⟩ := lift_encoded (r := r) (n := r) C
  refine ⟨M, rs, h3, ?_⟩
  intro v t
  refine (h v t).trans ?_
  unfold listens
  refine exists_congr fun u => ?_
  rw [hC (Fin.append v u)]
  simp only [check, Fin.append_left, Fin.append_right, one_ne_zero.ite_eq_left_iff]

theorem compile {r : ℕ} (A : Finset (Vec r)) :
    ∃ x : Word, ∀ (v : Vec r) (t : Bool), Live x (addr v t) ↔ listens A v := by
  obtain ⟨_, rs, _, h⟩ := compile_encoded A
  exact ⟨LocalCNF.encode rs, h⟩

end NativeSelector
