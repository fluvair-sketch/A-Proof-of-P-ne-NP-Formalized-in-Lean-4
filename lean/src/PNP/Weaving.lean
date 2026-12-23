import PNP.Transfer
import PNP.MixedDirections
import Weave.Anchored

/-!
Single-source orthogonal weaving on live 3SAT prefix batches. The address
M is a full linear map. The direction is derived from the two face sums of
one actual system of odd rows. The reader is chosen before the formula.
This is the forward (collapse-to-list) direction, not a lower bound.
-/
namespace PNP.Weaving
noncomputable section
open PNP.MixedDirections
open Weave.SharedFaces (V zero)
open Weave.AffineWall (S R)
open Weave.Anchored (Rows Accepts report)
open PNP.PrefixLanguage (Word Live)

abbrev Index (d : ℕ) := Fin d → F
abbrev Space := Fin 6 → F
abbrev Addr (d : ℕ) := Address (Index d) Space

def coord (s r : V) : Fin 6 → Bool
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2
  | 3 => r.1
  | 4 => r.2.1
  | 5 => r.2.2

def dir (s r : V) : Module.Dual F Space :=
  ∑ j : Fin 6, (if coord s r j then (1:F) else 0) • LinearMap.proj j

theorem dir_at (s r : V) (i : Fin 6) :
    dir s r (Pi.single i (1:F)) = (if coord s r i then 1 else 0) := by
  simp only [dir, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply]
  simp

theorem dir_ne {s r : V} (h : (s,r) ≠ (zero,zero)) : dir s r ≠ 0 := by
  intro hz
  have empty (i : Fin 6) : coord s r i = false := by
    have he := dir_at s r i
    rw [hz, LinearMap.zero_apply] at he
    cases hh : coord s r i with
    | false => rfl
    | true => simp [hh] at he
  apply h
  exact Prod.ext (Prod.ext (empty 0) (Prod.ext (empty 1) (empty 2)))
    (Prod.ext (empty 3) (Prod.ext (empty 4) (empty 5)))

def direction (a : Rows) := dir (S (report a)) (R (report a))

theorem direction_ne {a : Rows} (ha : Accepts a) : direction a ≠ 0 :=
  dir_ne (Weave.Verified.detects (ha.1 Weave.Anchored.base) ha.2)

/-- Indices are nonzero d-bit vectors, in the supplied public order.
Distinct indices refer to distinct prefixes at the same depth. -/
structure Batch (d : ℕ) where
  formula : Word
  depth : ℕ
  pref : Index d → Word
  order : List (Index d)
  once : order.Nodup
  full : ∀ i, i ∈ order ↔ i ≠ 0
  sameDepth : ∀ i ∈ order, (pref i).length = depth
  unique : ∀ i ∈ order, ∀ j ∈ order, pref i = pref j → i = j

variable {d : ℕ}

def Active (b : Batch d) (i : Index d) : Prop :=
  i ∈ b.order ∧ Live b.formula (b.pref i)

def first (u : Transfer.Reader) (b : Batch d) :=
  b.order.find? (fun i => u.answers b.formula (b.pref i))

theorem first_live {u : Transfer.Reader} (hu : Transfer.Correct u)
    {b : Batch d} (hb : ∃ i, Active b i) : ∃ i, first u b = some i ∧ Active b i := by
  obtain ⟨i,hi,hl⟩ := hb
  unfold first
  cases h : b.order.find? (fun j => u.answers b.formula (b.pref j)) with
  | none => exact False.elim (List.find?_eq_none.mp h i hi ((hu _ _).mpr hl))
  | some j =>
    have mark := List.find?_some h
    exact ⟨j,rfl,List.mem_of_find?_eq_some h,(hu _ _).mp mark⟩

/-- A single bit at each address. There is no per-address change of label or direction. -/
def response (u : Transfer.Reader) (a : Rows) (b : Batch d) (M : Addr d) : F :=
  match first u b with
  | none => 0
  | some i => direction a (M (word i))

/-- All decoders and all nonzero directions compete for the same list. -/
def ExactHit (b : Batch d) (a : Rows) (C : Addr d → F) : Prop :=
  ∃ i, Active b i ∧ (∀ M, C M = direction a (M (word i))) ∧
    indices (readable C) = {i}

theorem binary_bound (C : Addr d → F) : (indices (readable C)).ncard ≤ 1 := by
  have hr : (Set.range C).ncard ≤ 2 := by
    have h := Set.ncard_le_ncard (Set.subset_univ (Set.range C))
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card, F, ZMod.card] using h
  have h := report_bounds C hr
  exact (h.2.2.1.trans h.2.2.2.1).trans (by decide)

theorem exact_hit {u : Transfer.Reader} (hu : Transfer.Correct u)
    {a : Rows} (ha : Accepts a) {b : Batch d} (hb : ∃ i, Active b i) :
    ExactHit b a (response u a b) := by
  obtain ⟨i,hi,live⟩ := first_live hu hb
  have val (M : Addr d) : response u a b M = direction a (M (word i)) := by
    simp [response,hi]
  have mem : i ∈ indices (readable (response u a b)) := by
    refine ⟨direction a, (edge_iff_decoder _ _ _).mpr ?_⟩
    exact ⟨(b.full i).mp live.1,direction_ne ha,id,val⟩
  refine ⟨i,live,val,?_⟩
  have sub := (Set.ncard_le_one_iff_subsingleton).mp (binary_bound (response u a b))
  exact Set.ext fun j => ⟨fun hj => Set.mem_singleton_iff.mpr (sub hj mem),
    fun h => (Set.mem_singleton_iff.mp h).symm ▸ mem⟩

/-- This is a uniform construction, not a guess of a good report for each input. -/
structure Supply where
  reader : Transfer.Reader
  correct : Transfer.Correct reader
  middle : Rows
  legal : Accepts middle
  finite : ∃ alphabet : List (List Nat), ∀ x p,
    TriangleSimulation.signature reader.level (Complexity.pair x p) ∈ alphabet
  hit : ∀ {d : ℕ} (b : Batch d), (∃ i, Active b i) →
    ExactHit b middle (response reader middle b)

/-- Supply holds for every prescribed odd anchor, with just one free choice
of a legal extension. The hypotheses do not include a strict rank discount. -/
theorem supply_of_reader {u : Transfer.Reader} (hu : Transfer.Correct u)
    (f : Weave.OddCube.Filling) (hf : Weave.OddCube.Odd f) :
    ∃ s : Supply, s.reader = u ∧ s.middle Weave.Anchored.base = f := by
  obtain ⟨a,orig,ha,_⟩ := (Weave.Anchored.anchored_spectrum hf (true,false,false) zero).mpr
    (by unfold zero; decide)
  exact ⟨⟨u,hu,a,ha,Transfer.bounded_observations u,fun _ hb => exact_hit hu ha hb⟩,rfl,orig⟩

/-- Calibration: the existence of a binary protecting report has not, by itself,
made the existence of an exact prefix reader harder. -/
theorem supply_iff_reader : Nonempty Supply ↔ ∃ u : Transfer.Reader, Transfer.Correct u := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.reader,s.correct⟩
  · rintro ⟨u,hu⟩
    obtain ⟨s,_,_⟩ := supply_of_reader hu Weave.OddCube.delta rfl
    exact ⟨s⟩

end
end PNP.Weaving
