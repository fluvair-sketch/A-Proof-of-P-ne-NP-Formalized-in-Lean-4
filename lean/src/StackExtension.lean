import StackQueries
import OnlineExtension
import HiddenPanel

/-! Same function, same input bits, two access models. The upper and
lower bounds quantify over *all* Boolean families, not only the sparse
families used to construct the relative counterexample. -/
namespace BarrierRoundTrip.Stack
open ProjectedDensity OnlineExtension
open Weave.OddCube (Corner Filling)
open HiddenPanel (Coords address unpack)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

variable {m n : ℕ}
abbrev Axes (m n : ℕ) := Fin m ⊕ Coords n
def addr (a : Address m n) : Axes m n → Bool :=
  Sum.elim a.1 (address a.2.2.1 a.2.1 a.2.2.2)

def coordinates (x : Axes m n → Bool) : Address m n :=
  (x ∘ Sum.inl, unpack (fun j => x (.inr (.inl (.inr j)))),
    unpack (fun i => x (.inr (.inl (.inl i)))), fun w => x (.inr (.inr w)))

theorem recover (a : Address m n) : coordinates (addr a) = a := rfl

def rename {X Y : Type} (g : X → Y) : Raw.Tree X → Raw.Tree Y
  | .leaf b => .leaf b
  | .ask x next => .ask (g x) (fun b => rename g (next b))

theorem rename_run {X Y : Type} (g : X → Y) (R : Raw.Tree X) (t : Y → Bool) :
    (rename g R).run t = R.run (t ∘ g) := by
  induction R with
  | leaf => rfl
  | ask x next ih => rw [rename,Raw.Tree.run,Raw.Tree.run,ih]; rfl

theorem rename_depth {X Y : Type} (g : X → Y) (R : Raw.Tree X) :
    (rename g R).depth = R.depth := by
  induction R with
  | leaf => rfl
  | ask x next ih => rw [rename,Raw.Tree.depth,Raw.Tree.depth,ih,ih]

def property (m n : ℕ) (t : Table (Axes m n)) := raw m n (t ∘ addr)

theorem raw_budget (m n d : ℕ) :
    (∃ S : Raw.Tree (Axes m n → Bool), S.depth ≤ d ∧ ∀ t, S.run t = property m n t)
      ↔ 2^(m+n+6) ≤ d := by
  constructor
  · rintro ⟨S,le,ok⟩
    have works (x : Address m n → Bool) : (rename coordinates S).run x = raw m n x := by
      rw [rename_run,ok,property]
      rfl
    have h := Raw.lower (raw m n) (nonzero m n) _ works
    rw [size,rename_depth] at h
    exact h.trans le
  · intro le
    obtain ⟨R,ok,depth⟩ := Raw.upper (raw m n)
    refine ⟨rename addr R,?_,fun t => ?_⟩
    · rwa [rename_depth,depth,size]
    · rw [rename_run,ok]; rfl

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
def solves (f : Filling) (R : ExtensionBound.Tree K (Axes m n)) :=
  ∀ t P, Extends t P → (R.run P = true ↔ accepts f (expand (t ∘ addr)))

theorem algebraic_budget (i : ι) {f : Filling} (hf : Weave.OddCube.Odd f) (m n d : ℕ) :
    (∃ R : ExtensionBound.Tree K (Axes m n), R.depth ≤ d ∧ solves f R) ↔
      2^(m+n+6) ≤ d := by
  have sim := OnlineExtension.no_gain (K:=K) i (fun _ => True) (property m n) d
  simp only [true_implies] at sim
  refine Iff.trans ?_ (sim.trans (raw_budget m n d))
  apply exists_congr
  intro R
  apply and_congr_right
  intro _
  constructor
  · exact fun h t P valid => Bool.eq_iff_iff.mpr ((h t P valid).trans (raw_iff hf _).symm)
  · exact fun h t P valid => by rw [h t P valid,property,raw_iff hf]

section Truncate
variable {σ : Type}
omit [∀ i, Fintype (K i)] in
def spent (R : ExtensionBound.Tree K σ) (P : Family K σ) : ℕ :=
  match R with
  | .leaf _ => 0
  | .ask i x next => spent (next (MvPolynomial.eval x (P i))) P + 1

def stop (R : ExtensionBound.Tree K σ) : ℕ → ExtensionBound.Tree K σ
  | 0 => match R with
    | .leaf b => .leaf b
    | .ask _ _ _ => .leaf false
  | z+1 => match R with
    | .leaf b => .leaf b
    | .ask i x next => .ask i x fun b => stop (next b) z

omit [∀ i, Fintype (K i)] in
theorem stop_run (R : ExtensionBound.Tree K σ) (P : Family K σ) (d : ℕ)
    (le : spent R P ≤ d) : (stop R d).run P = R.run P := by
  induction d generalizing R with
  | zero => cases R <;> first | rfl | (rw [spent] at le; omega)
  | succ d ih =>
    cases R with
    | leaf => rfl
    | ask i x next =>
      rw [spent] at le
      rw [stop,ExtensionBound.Tree.run,ExtensionBound.Tree.run]
      exact ih _ (Nat.le_of_succ_le_succ le)

omit [∀ i, Field (K i)] in
theorem stop_depth (R : ExtensionBound.Tree K σ) (d : ℕ) : (stop R d).depth ≤ d := by
  induction d generalizing R with
  | zero => cases R <;> exact le_rfl
  | succ d ih =>
    cases R with
    | leaf => exact Nat.zero_le _
    | ask i x next =>
      rw [stop,ExtensionBound.Tree.depth]
      exact Nat.succ_le_succ (Finset.sup_le fun z _ => ih (next z))
end Truncate

/-- Inconsistent branches of a tree do not account for the lower bound. -/
theorem actual (i : ι) {f : Filling} (hf : Weave.OddCube.Odd f)
    (R : ExtensionBound.Tree K (Axes m n)) (ok : solves f R) :
    ∃ t P, Extends t P ∧ 2^(m+n+6) ≤ spent R P := by
  by_contra! small
  let d := 2^(m+n+6)-1
  have bound : 2^(m+n+6) ≤ d := by
    apply (algebraic_budget (K:=K) i hf m n d).mp
    refine ⟨stop R d,stop_depth _ _,fun t P good => ?_⟩
    have short := small t P good
    rw [stop_run R P d (by unfold d; omega)]
    exact ok t P good
  have pos : 0 < (2:ℕ)^(m+n+6) := Nat.pow_pos (by decide)
  unfold d at bound
  omega

end
end BarrierRoundTrip.Stack

#print axioms BarrierRoundTrip.Stack.raw_budget
#print axioms BarrierRoundTrip.Stack.algebraic_budget
#print axioms BarrierRoundTrip.Stack.actual
