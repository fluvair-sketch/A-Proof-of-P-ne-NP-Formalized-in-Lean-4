import CrossEndpoint

/-! # All decoders at one fixed complete level, as finitely many P policies -/
namespace Palette
open PNP LivePairs FixedTests OnePoint Complexity
open PNP.TriangleSimulation (signature signature_finite)
open scoped Classical
noncomputable section

abbrev Name := List ℕ
abbrev Table := Name → Bool

def pool (k : ℕ) : Finset Name := (signature_finite k).choose.toFinset

theorem reported (k : ℕ) (x : List Bool) : signature k x ∈ pool k :=
  List.mem_toFinset.mpr ((signature_finite k).choose_spec x)

theorem inside (k : ℕ) (q : Query) : view k q ∈ pool k := reported k _

def test (k : ℕ) (d : Table) : Language := {w | d (signature k w) = true}

theorem testP (k : ℕ) (d : Table) : test k d ∈ P :=
  FPPred.mem_P (FixedTests.read k (fun t => d t = true))

def menu (k : ℕ) : List Language :=
  (pool k).powerset.toList.map (fun B => test k (fun s => decide (s ∈ B)))

theorem legal (k : ℕ) : ∀ H ∈ menu k, H ∈ P := by
  intro H e
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp e
  exact testP _ _

/-- Agreement on the occupied alphabet is enough. This always enumerates
whole policies; no enumeration of an infinite function type is required. -/
theorem covers (k : ℕ) (d : Table) : test k d ∈ menu k := by
  let B := (pool k).filter (fun a => d a = true)
  refine List.mem_map.mpr ⟨B,Finset.mem_toList.mpr (Finset.mem_powerset.mpr
    (Finset.filter_subset _ _)),?_⟩
  ext x
  change (decide (signature k x ∈ B) = true ↔ d (signature k x) = true)
  simp only [decide_eq_true_eq,B,Finset.mem_filter,reported,true_and]

/-- A signature at which the positive answer is safe even without seeing a witness. -/
def safe (k : ℕ) : Language :=
  {w | ∀ p : Query, view k p = signature k w → yes p}

theorem safeP (k : ℕ) : safe k ∈ P :=
  FPPred.mem_P (FixedTests.read k (fun a => ∀ p, view k p = a → yes p))

theorem safe_sound (k : ℕ) (q : Query) (h : packed q ∈ safe k) : yes q := h q rfl

theorem dead {k : ℕ} {q : Query} (h : packed q ∉ safe k) :
    ∃ p : Query, ¬ yes p ∧ view k p = view k q := by
  by_contra none
  exact h (fun p eq => Classical.byContradiction (fun neg => none ⟨p,neg,eq⟩))

/-- Every sound P certificate is avoided near an original two-sided point.
The input can be arbitrarily close to a fixed z, not a new point per certificate. -/
theorem avoid {z : Point} (hz : Exceptional z) (k : ℕ) (A : Language) (hp : A ∈ P)
    (sound : ∀ p, packed p ∈ A → yes p) :
    ∃ q, yes q ∧ packed q ∉ A ∧ ∀ j ≤ k, profile q j = z j := by
  obtain ⟨m,cap⟩ := (test_iff A).mp hp
  obtain ⟨p,hp,ep⟩ := realize hz.1 (max k m)
  obtain ⟨q,hq,eq⟩ := realize hz.2 (max k m)
  have names := (entry_eq m p q).mp ((ep m (le_max_right k m)).trans (eq m (le_max_right k m)).symm)
  have h : packed p ∈ A ↔ packed q ∈ A := decide_eq_decide.mp
    (cap.constant_on_types (u:=packed p) (v:=packed q) names)
  exact ⟨p,hp,fun a => hq (sound q (h.mp a)),fun j le => ep j (le.trans (le_max_left _ _))⟩
end
end Palette
