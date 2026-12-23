import RealQuery

/-! # One 3SAT board for every mask of a two-output network

The first `d` witness bits copy the first `d` input ports. The next bit
selects the unconditional branch or the output test. All remaining bits
belong to a single tableau, independent of the mask and branch.
-/

namespace SolverImage
open GateSelf
open PNP.PrefixLanguage (Word Live)
open LocalCNF (Rule All Holds formula encode decode)

def mask {d : ℕ} (a : Vec d) : Word := List.ofFn fun i => decide (a i = 1)

theorem mask_length {d : ℕ} (a : Vec d) : (mask a).length = d := by
  rw [mask, List.length_ofFn]

private theorem decode_mask {d : ℕ} (a : Vec d) : decode d (mask a) = a := by
  have bit : ∀ b : F, (if decide (b = 1) then (1 : F) else 0) = b := by decide
  funext i
  have hi : i.val < (mask a).length := by rw [mask_length]; exact i.isLt
  simp only [decode, Complexity.SAT.Assignment.get, List.getElem?_eq_getElem hi]
  simp only [mask, List.getElem_ofFn]
  exact bit (a i)

theorem mask_injective {d : ℕ} : Function.Injective (@mask d) := by
  intro a b h
  rw [← decode_mask a, h, decode_mask]

private theorem decode_pin {d m : ℕ} (a : Vec d) (t : Word) (i : Fin d) :
    decode (d+m) (mask a ++ t) (Fin.castAdd m i) = a i := by
  have hi : i.val < (mask a).length := by rw [mask_length]; exact i.isLt
  change (if Complexity.SAT.Assignment.get (mask a ++ t) i.val then (1 : F) else 0) = a i
  rw [Complexity.SAT.Assignment.get_append_left _ _ _ hi]
  exact congrFun (decode_mask a) i

private theorem decode_off {d N : ℕ} (a : Vec d) (t : Word) :
    decode (d+(N+1)) (mask a ++ (false :: t)) (Fin.natAdd d 0) ≠ 1 := by
  change (if Complexity.SAT.Assignment.get (mask a ++ (false :: t)) d then (1 : F) else 0) ≠ 1
  rw [Complexity.SAT.Assignment.get, List.getElem?_append_right (mask_length a).le,
    mask_length, Nat.sub_self]
  exact (zero_ne_one : (0 : F) ≠ 1)

private theorem mask_append {d m : ℕ} (a : Vec d) (z : Vec m) :
    mask (Fin.append a z) = mask a ++ mask z := by
  simp [mask, List.ofFn_add]

private theorem mask_push {N : ℕ} (b : F) (z : Vec N) :
    mask (push b z) = decide (b = 1) :: mask z := by
  simp only [mask, List.ofFn_succ, push_zero, push_succ]
  rfl

/-- Use the actual satisfying assignment so the requested prefix is retained. -/
private theorem live_prefix {d N : ℕ} (rs : List (Rule (d+(N+1))))
    (a : Vec d) (b : F) (z : Vec N) (h : All rs (Fin.append a (push b z))) :
    Live (encode rs) (mask a ++ [decide (b = 1)]) := by
  refine ⟨mask (Fin.append a (push b z)), ?_, mask z, ?_⟩
  · refine ⟨⟨formula rs, rfl, ?_, ?_⟩,
      (Complexity.SAT.ThreeSAT.Syntax.encode_mem_language_iff (formula rs)).2
        (LocalCNF.formula_is3CNF rs)⟩
    · rw [mask_length]
      exact Nat.le.step (LocalCNF.length_encode rs)
    · rw [LocalCNF.eval_formula, decode_mask]
      exact h
  · rw [mask_append, mask_push, List.append_assoc]; rfl

private def liftRule (d : ℕ) {N : ℕ} (c : Rule N) : Rule (d+(N+1)) :=
  ⟨Fin.natAdd d c.i.succ, Fin.natAdd d c.j.succ, Fin.natAdd d c.k.succ, c.ok⟩

private def pinRule {d N : ℕ} (p : Fin d → Fin N) (i : Fin d) : Rule (d+(N+1)) :=
  ⟨Fin.natAdd d (p i).succ, Fin.castAdd (N+1) i, Fin.castAdd (N+1) i,
    fun u v _ => decide (u = v)⟩

private def maskBoard {d N : ℕ} (cs : List (Rule N)) (p : Fin d → Fin N)
    (ox : Fin 2 → Fin N) : List (Rule (d+(N+1))) :=
  ⟨Fin.natAdd d 0, Fin.natAdd d (ox 0).succ, Fin.natAdd d (ox 1).succ,
    fun b u v => decide (b = 1 ∨ (u = 1 ∧ v ≠ 1))⟩ ::
    (List.ofFn (pinRule p) ++ cs.map (liftRule d))

private theorem maskBoard_iff {d N : ℕ} (cs : List (Rule N)) (p : Fin d → Fin N)
    (ox : Fin 2 → Fin N) (w : Vec (d+(N+1))) :
    All (maskBoard cs p ox) w ↔
      (w (Fin.natAdd d 0) = 1 ∨
        (w (Fin.natAdd d (ox 0).succ) = 1 ∧ w (Fin.natAdd d (ox 1).succ) ≠ 1)) ∧
      (∀ i, w (Fin.natAdd d (p i).succ) = w (Fin.castAdd (N+1) i)) ∧
      All cs (fun j => w (Fin.natAdd d j.succ)) := by
  have tail : All (List.ofFn (pinRule p) ++ cs.map (liftRule d)) w ↔
      (∀ i, w (Fin.natAdd d (p i).succ) = w (Fin.castAdd (N+1) i)) ∧
      All cs (fun j => w (Fin.natAdd d j.succ)) := by
    constructor
    · intro h
      constructor
      · intro i
        apply of_decide_eq_true
        exact h (pinRule p i) (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      · intro c hc
        exact h (liftRule d c) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    · rintro ⟨hp, hc⟩ r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
        exact decide_eq_true (hp i)
      · obtain ⟨c, h, rfl⟩ := List.mem_map.mp hr
        exact hc c h
  rw [← tail]
  simp only [maskBoard, All, List.mem_cons, forall_eq_or_imp, Holds, decide_eq_true_eq]

/-- The prefix adds exactly `d + 1` variables and as many rules to the tableau. -/
theorem one_board_bounded {d n : ℕ} (C : Net 2 (d+n)) :
    ∃ (M : ℕ) (rs : List (Rule M)), M = d + n + rs.length ∧
      rs.length ≤ d + (2 * (d+n+C.cost+3) + C.cost * (2 * (d+n+C.cost+3) + 1)) + 1 ∧
      ∀ a : Vec d, Live (encode rs) (mask a ++ [true]) ∧
        (Live (encode rs) (mask a ++ [false]) ↔
          ∃ v : Vec n, C.run (Fin.append a v) 0 = 1 ∧ C.run (Fin.append a v) 1 ≠ 1) := by
  obtain ⟨N, cs, ix, ox, hN, size, hs, ht⟩ := Tableau.represents_bounded C
  let p := fun i : Fin d => ix (Fin.castAdd n i)
  let rs := maskBoard cs p ox
  have len : rs.length = d + cs.length + 1 := by
    simp only [rs, maskBoard, List.length_cons, List.length_append, List.length_ofFn,
      List.length_map]
  refine ⟨d+(N+1), rs, by omega, by omega, ?_⟩
  intro a
  have extend (b : F) (v : Vec n)
      (hb : b = 1 ∨ (C.run (Fin.append a v) 0 = 1 ∧ C.run (Fin.append a v) 1 ≠ 1)) :
      Live (encode rs) (mask a ++ [decide (b = 1)]) := by
    obtain ⟨z, hz, inputs⟩ := ht (Fin.append a v)
    have hp (i : Fin d) : z (p i) = a i :=
      (congrFun inputs (Fin.castAdd n i)).trans (Fin.append_left a v i)
    rw [← inputs, ← hs z hz] at hb
    apply live_prefix rs a b z
    apply (maskBoard_iff cs p ox (Fin.append a (push b z))).mpr
    simp only [Fin.append_left, Fin.append_right, push_zero, push_succ]
    exact ⟨hb, hp, hz⟩
  constructor
  · simpa using extend 1 (fun _ => 0) (Or.inl rfl)
  · constructor
    · rintro ⟨w, hw, t, rfl⟩
      rw [List.append_assoc] at hw
      let full := decode (d+(N+1)) (mask a ++ (false :: t))
      let z : Vec N := fun j => full (Fin.natAdd d j.succ)
      obtain ⟨out, pins, legal⟩ := (maskBoard_iff cs p ox full).mp (LocalCNF.sound rs _ hw)
      have left : (fun i : Fin d => z (ix (Fin.castAdd n i))) = a := by
        funext i
        exact (pins i).trans (decode_pin (m := N+1) a (false :: t) i)
      let v : Vec n := fun i => z (ix (Fin.natAdd d i))
      have join : Fin.append a v = (fun i => z (ix i)) := by
        rw [← left]
        exact Fin.append_castAdd_natAdd (f := fun i => z (ix i))
      refine ⟨v, ?_⟩
      rw [join, ← hs z legal]
      exact out.resolve_left (decode_off (N := N) a t)
    · rintro ⟨v, hv⟩
      simpa using extend 0 v (Or.inr hv)

/-- The same encoded word serves every mask, with an always-live true branch. -/
theorem one_board {d n : ℕ} (C : Net 2 (d+n)) :
    ∃ x : Word, ∀ a : Vec d, Live x (mask a ++ [true]) ∧
      (Live x (mask a ++ [false]) ↔
        ∃ v : Vec n, C.run (Fin.append a v) 0 = 1 ∧ C.run (Fin.append a v) 1 ≠ 1) := by
  obtain ⟨M, rs, _, _, h⟩ := one_board_bounded C
  exact ⟨encode rs, h⟩

end SolverImage
