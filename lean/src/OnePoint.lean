import Mathlib.Logic.Equiv.List
import LimitPoint
import LivePairs
import FiniteSplit

/-!
# A single exceptional observation fiber for actual prefix truth

Each coordinate of the profile codes the *entire* signature, not a rank,
a sample of probes, a numerical sum, or a gate budget. The ambient space
is a countable product of discrete spaces. Closures use actual observations.
-/
namespace OnePoint
open Filter Topology LivePairs PNP
abbrev Point := ℕ → ℕ

def entry (k : ℕ) (q : Query) := Encodable.encode (view k q)
def profile : Query → Point := LimitPoint.display entry

theorem entry_eq (k : ℕ) (x y : Query) : entry k x = entry k y ↔ view k x = view k y :=
  Encodable.encode_injective.eq_iff

theorem finite (k : ℕ) : (Set.range (entry k)).Finite := by
  apply ((small k).image Encodable.encode).subset
  rintro _ ⟨q,rfl⟩
  exact ⟨view k q,⟨q,rfl⟩,rfl⟩

theorem refines (k l : ℕ) (le : k ≤ l) (x y : Query) (h : entry l x = entry l y) :
    entry k x = entry k y := (entry_eq _ _ _).mpr (lower le ((entry_eq _ _ _).mp h))

def side (P : Set Query) := closure (profile '' P)
def pos := {q : Query | yes q}
def neg := {q : Query | ¬ yes q}
def Exceptional (z : Point) := z ∈ side pos ∧ z ∈ side neg

/-- A common point for any two specified families. This does not combine
one pair for the first family of probes with a different pair for another. -/
theorem same_limit (P N : Set Query) :
    (∃ z, z ∈ side P ∧ z ∈ side N) ↔
    ∀ k, ∃ x ∈ P, ∃ y ∈ N, view k x = view k y := by
  unfold side profile
  rw [LimitPoint.shared_iff entry finite refines P N]
  simp only [entry_eq]

/-- Native R1, with a single existentially quantified point. -/
theorem one_point : ArithmeticTransfer.SourceTransfer ↔ ∃ z : Point, Exceptional z := by
  rw [levels]
  unfold Exceptional
  rw [same_limit]
  constructor
  · intro h k
    obtain ⟨p,op,e⟩ := h k
    exact ⟨p.1,op.1,p.2,op.2,e⟩
  · intro h k
    obtain ⟨x,hx,y,hy,e⟩ := h k
    exact ⟨(x,y),⟨hx,hy⟩,e⟩

/-- One neighborhood on which a single answer works on all real queries.
The definition does not prescribe a truth value at a non-realized limit. -/
def LocalAnswer (z : Point) := ∃ U ∈ 𝓝 z, ∃ b : Bool,
  ∀ q, profile q ∈ U → (yes q ↔ b = true)

theorem local_obstruction (z : Point) : Exceptional z ↔ ¬ LocalAnswer z := by
  constructor
  · rintro ⟨hp,hn⟩ ⟨U,hU,b,ok⟩
    obtain ⟨_,h₁,x,hx,rfl⟩ := mem_closure_iff_nhds.mp hp U hU
    obtain ⟨_,h₂,y,hy,rfl⟩ := mem_closure_iff_nhds.mp hn U hU
    exact hy ((ok y h₂).mpr ((ok x h₁).mp hx))
  · intro h
    constructor
    · apply mem_closure_iff_nhds.mpr
      intro U hU
      by_contra none
      apply h
      refine ⟨U,hU,false,fun q hq => ⟨fun y => ?_,fun e => (Bool.false_ne_true e).elim⟩⟩
      exact (none ⟨profile q,hq,q,y,rfl⟩).elim
    · apply mem_closure_iff_nhds.mpr
      intro U hU
      by_contra none
      apply h
      refine ⟨U,hU,true,fun q hq => ⟨fun _ => rfl,fun _ => ?_⟩⟩
      exact Classical.byContradiction fun no => none ⟨profile q,hq,q,no,rfl⟩

theorem one_bad_germ : ArithmeticTransfer.SourceTransfer ↔ ∃ z : Point, ¬ LocalAnswer z := by
  rw [one_point]
  exact exists_congr local_obstruction

/-- A point on the positive side and on the negative side cannot itself be
the profile of a single finite query. -/
theorem ordinary (q : Query) : ¬ Exceptional (profile q) := by
  obtain ⟨k,fix⟩ := FiniteSplit.isolate q
  rintro ⟨p,n⟩
  obtain ⟨x,hx,e⟩ := LimitPoint.recover entry pos p k
  obtain ⟨y,hy,f⟩ := LimitPoint.recover entry neg n k
  have h1 : x = q := fix x ((entry_eq k x q).mp e)
  have h2 : y = q := fix y ((entry_eq k y q).mp f)
  subst x;subst y
  exact hy hx

theorem realize {z : Point} {P : Set Query} (h : z ∈ side P) (k : ℕ) :
    ∃ q ∈ P, ∀ j ≤ k, profile q j = z j := by
  obtain ⟨q,hq,e⟩ := LimitPoint.recover entry P h k
  refine ⟨q,hq,fun j le => ?_⟩
  -- Use one neighborhood for both coordinates, hence one representative.
  have op (i : ℕ) : IsOpen {w : Point | w i = z i} := by
    have ev : Continuous (fun w : Point => w i) := continuous_apply i
    exact (isOpen_discrete ({z i} : Set ℕ)).preimage ev
  obtain ⟨_,⟨hJ,hK⟩,r,_,rfl⟩ := mem_closure_iff.mp h _ ((op j).inter (op k)) ⟨rfl,rfl⟩
  exact (refines j k le q r (e.trans (Eq.symm hK))).trans hJ

/-- Any two certified sides suffice. No completeness assumption on the
negative certificate system is needed for this direction. -/
theorem signed_source {P N : Set Query} (p : P ⊆ pos) (n : N ⊆ neg)
    {z : Point} (hp : z ∈ side P) (hn : z ∈ side N) : ArithmeticTransfer.SourceTransfer := by
  exact one_point.mpr ⟨z,closure_mono (Set.image_mono p) hp,closure_mono (Set.image_mono n) hn⟩
end OnePoint
