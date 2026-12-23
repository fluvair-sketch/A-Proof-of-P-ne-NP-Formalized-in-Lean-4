import HiddenPanel
import ExtensionTree

/-!
Exact adaptive deterministic query complexity of deciding a Cauchy
total on the two promised panel families. The positive family has
an explicit existential--universal description of polynomial length.
-/
namespace BarrierRoundTrip.HiddenPanel
open BarrierRoundTrip.ExtensionBound (Tree vertex)
open Weave.OddCube (Corner Filling origin)
open ProjectedDensity (Table Witness project)
open MvPolynomial Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {f : Filling}

/-- Guess the n-bit witness and check all n+6 address bits. -/
def ShortSpec (T : Table n) : Prop :=
  ∃ a : Witness n, ∀ r s w, T r s w = true ↔ s = r ∧ w = a

theorem short_panel (b : Bool) (a : Witness n) :
    ShortSpec (panel b a) ↔ b = true := by
  constructor
  · rintro ⟨w,h⟩
    exact (read_one_cell b a).mp ⟨w,(h origin origin w).mpr ⟨rfl,rfl⟩⟩
  · rintro rfl
    exact ⟨a,fun r s w => unique true a r s w⟩

theorem spec_iff (hf : Weave.OddCube.Odd f) (b : Bool) (a : Witness n) :
    ShortSpec (panel b a) ↔ LocalNatural.total f (project (panel b a)) = 1 :=
  (short_panel b a).trans (outcome hf b a).symm

/-- A fixed list of Boolean addresses separating every oppositely
labelled pair must hit each possible witness coordinate. -/
theorem separating_size (H : Finset (Corner × Corner × Witness n))
    (dist : ∀ a : Witness n, ∃ x ∈ H,
      panel true a x.1 x.2.1 x.2.2 ≠ panel false a x.1 x.2.1 x.2.2) :
    2^n ≤ H.card := by
  have all : (univ : Finset (Witness n)) ⊆ H.image (fun x => x.2.2) := by
    intro a _
    obtain ⟨x,hx,ne⟩ := dist a
    refine mem_image.mpr ⟨x,hx,?_⟩
    by_contra bad
    apply ne
    simp [panel,bad]
  have size := (card_le_card all).trans card_image_le
  simpa only [card_univ,Witness,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using size

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]

def Solves (f : Filling) (R : Tree K (Coords n)) : Prop :=
  ∀ (b : Bool) (a : Witness n) (P : ∀ i, MvPolynomial (Coords n) (K i)),
    (∀ i, Extends (panel b a) (P i)) →
    (R.run P = true ↔ LocalNatural.total f (project (panel b a)) = 1)

/-- The all-zero transcript is realizable by both promised inputs
with exactly the same hidden witness. -/
theorem indistinguishable (R : Tree K (Coords n)) (small : R.count < 2^n) :
    ∃ (a : Witness n) (H : Bool → ∀ i, MvPolynomial (Coords n) (K i)),
      (∀ b i, Extends (panel b a) (H b i)) ∧ ∀ b, R.run (H b) = R.allZero := by
  obtain ⟨a,H,ok,zero⟩ := hidden_panel R.record (lt_of_le_of_lt R.card_le_count small)
  exact ⟨a,H,ok, fun b => R.match_zero _ (zero b)⟩

theorem lower (hf : Weave.OddCube.Odd f) (R : Tree K (Coords n)) (ok : Solves f R) :
    2^n ≤ R.depth := by
  apply le_trans _ R.count_le_depth
  by_contra! small
  obtain ⟨a,H,valid,same⟩ := indistinguishable R small
  have both (b : Bool) : R.allZero = true ↔ b = true := by
    rw [← same b]
    exact (ok b a _ (valid b)).trans (outcome hf b a)
  exact Bool.false_ne_true ((both false).mp ((both true).mpr rfl))

def calls (R : Tree K (Coords n)) (P : ∀ i, MvPolynomial (Coords n) (K i)) : ℕ :=
  match R with
  | .leaf _ => 0
  | .ask i y next => calls (next (eval y (P i))) P + 1

private def cap (R : Tree K (Coords n)) : ℕ → Tree K (Coords n)
  | 0 => match R with
    | .leaf b => .leaf b
    | .ask _ _ _ => .leaf false
  | t+1 => match R with
    | .leaf b => .leaf b
    | .ask i y next => .ask i y (fun z => cap (next z) t)

omit [∀ i, Fintype (K i)] in
private theorem cap_correct (R : Tree K (Coords n)) (t : ℕ)
    (P : ∀ i, MvPolynomial (Coords n) (K i)) (within : calls R P ≤ t) :
    (cap R t).run P = R.run P := by
  induction t generalizing R with
  | zero =>
    cases R with
    | leaf => rfl
    | ask => rw [calls] at within; omega
  | succ t ih =>
    cases R with
    | leaf => rfl
    | ask i y next =>
      rw [calls] at within
      rw [cap,Tree.run,Tree.run]
      exact ih _ (Nat.le_of_succ_le_succ within)

omit [∀ i, Field (K i)] in
private theorem cap_bound (R : Tree K (Coords n)) (t : ℕ) :
    (cap R t).depth ≤ t := by
  induction t generalizing R with
  | zero => cases R <;> rfl
  | succ t ih =>
    cases R with
    | leaf => exact Nat.zero_le _
    | ask i y next =>
      rw [cap,Tree.depth]
      exact Nat.succ_le_succ (Finset.sup_le fun z _ => ih (next z))

/-- The cost is attained on a promised input. An overly deep tree
whose only long paths are inconsistent with the promise cannot evade it. -/
theorem actual_lower (hf : Weave.OddCube.Odd f) (R : Tree K (Coords n)) (ok : Solves f R) :
    ∃ (b : Bool) (a : Witness n) (P : ∀ i, MvPolynomial (Coords n) (K i)),
      (∀ i, Extends (panel b a) (P i)) ∧ 2^n ≤ calls R P := by
  by_contra! short
  have works : Solves f (cap R (2^n-1)) := by
    intro b a P valid
    have less := short b a P valid
    rw [cap_correct R _ P (by omega)]
    exact ok b a P valid
  have impossible := (lower hf _ works).trans (cap_bound R _)
  have pos : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  omega

private def scanCell (i : ι) : List (Witness n) → Tree K (Coords n)
  | [] => .leaf false
  | w::ws => .ask i (vertex (address origin origin w))
      fun z => if z = 1 then .leaf true else scanCell i ws

private theorem scan_bound (i : ι) (ws : List (Witness n)) :
    (scanCell (K:=K) i ws).depth ≤ ws.length := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih =>
    rw [scanCell,Tree.depth,List.length_cons]
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro z _
    split
    · exact Nat.zero_le _
    · exact ih

omit [∀ i, Fintype (K i)] in
private theorem scan_correct (i : ι) (ws : List (Witness n)) (T : Table n)
    (P : ∀ j, MvPolynomial (Coords n) (K j)) (ok : Extends T (P i)) :
    (scanCell i ws).run P = true ↔ ∃ w ∈ ws, T origin origin w = true := by
  induction ws with
  | nil => simp [scanCell,Tree.run]
  | cons w ws ih =>
    rw [scanCell,Tree.run,ok.2]
    cases e : T origin origin w <;> simp [Tree.run,e,ih]

/-- With at least one available field, Boolean queries to row 000,
column 000 attain the lower bound, even for arbitrary extensions. -/
theorem optimal (hf : Weave.OddCube.Odd f) (n : ℕ) (i : ι) :
    ∃ R : Tree K (Coords n), Solves f R ∧ R.depth = 2^n := by
  let ws := (univ : Finset (Witness n)).toList
  let R : Tree K (Coords n) := scanCell i ws
  have ok : Solves f R := by
    intro b a P h
    rw [show R = scanCell i ws from rfl, scan_correct i _ _ P (h i), outcome hf]
    simpa only [ws, mem_toList, mem_univ, true_and] using read_one_cell b a
  have up : R.depth ≤ 2^n :=
    (scan_bound (K:=K) i ws).trans_eq (by
      rw [show ws = (univ : Finset (Witness n)).toList from rfl,length_toList,card_univ]
      simp [Witness])
  exact ⟨R,ok,up.antisymm (lower hf R ok)⟩

end
end BarrierRoundTrip.HiddenPanel

#print axioms BarrierRoundTrip.HiddenPanel.spec_iff
#print axioms BarrierRoundTrip.HiddenPanel.separating_size
#print axioms BarrierRoundTrip.HiddenPanel.indistinguishable
#print axioms BarrierRoundTrip.HiddenPanel.lower
#print axioms BarrierRoundTrip.HiddenPanel.actual_lower
#print axioms BarrierRoundTrip.HiddenPanel.optimal
