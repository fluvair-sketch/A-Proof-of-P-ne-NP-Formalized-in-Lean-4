import WholeFiber

/-! # Distinguish hard selection from the common decision boundary

A sound test can certify existence without having to output a witness.
Consequently replacing 'successful FP repair' by 'sound P test' can
shrink a pointwise obstruction. When can the inclusion be strict?
-/
namespace TwoCores
open CheckedMenu NoRepair FixedTests LivePairs OnePoint Complexity
open scoped Classical
noncomputable section

def accepts (A : Language) := {q : Query | packed q ∈ A}
def safe (A : Language) := ∀ q, packed q ∈ A → yes q

theorem incompatible (A : Language) (hp : A ∈ P) (trust : safe A) {z : Point}
    (negative : z ∈ side neg) : z ∉ side (accepts A) := by
  intro inA
  obtain ⟨k,read⟩ := (test_iff A).mp hp
  obtain ⟨q,hq,eq⟩ := LimitPoint.recover entry _ inA k
  obtain ⟨r,hr,er⟩ := LimitPoint.recover entry _ negative k
  have same : packed q ∈ A ↔ packed r ∈ A := decide_eq_decide.mp
    (read.constant_on_types (u:=packed q) (v:=packed r) ((entry_eq _ _ _).mp (eq.trans er.symm)))
  exact hr (trust _ (same.mp hq))

theorem only_yes {z : Point} (positive : z ∈ side pos) (notE : ¬Exceptional z) :
    ∃ k, ∀ q, profile q k=z k → yes q := by
  by_contra! no
  apply notE;refine ⟨positive,Orbit.close_side _ ?_⟩
  intro k
  obtain ⟨q,e,dead⟩ := no k
  obtain ⟨r,_,near⟩ := realize positive k
  refine ⟨q,dead,fun i le => ?_⟩
  exact (refines _ _ le _ _ (e.trans (near k le_rfl).symm)).trans (near i le)

def cylinder (z : Point) (k : ℕ) : Language :=
  {v | Encodable.encode (PNP.TriangleSimulation.signature k v)=z k}

theorem cylinderP (z : Point) (k : ℕ) : cylinder z k ∈ P :=
  FPPred.mem_P (FixedTests.read k (fun a => Encodable.encode a=z k))

theorem in_cylinder {z : Point} (positive : z ∈ side pos) (k : ℕ) :
    z ∈ side (accepts (cylinder z k)) := by
  refine Orbit.close_side _ ?_
  intro i
  obtain ⟨q,_,near⟩ := realize positive (max k i)
  exact ⟨q,near k (le_max_left _ _),fun j le => near _ (le.trans (le_max_right _ _))⟩

theorem decision (z : Point) : Exceptional z ↔
    z ∈ side pos ∧ ∀ A ∈ P, safe A → z ∉ side (accepts A) := by
  constructor
  · intro h;exact ⟨h.1,fun a hp trust => incompatible _ hp trust h.2⟩
  · rintro ⟨hp,h⟩;by_contra no
    obtain ⟨k,ok⟩ := only_yes hp no
    exact h _ (cylinderP z k) ok (in_cylinder hp k)

theorem included {z : Point} (e : Exceptional z) : hard Set.univ z := by
  refine ⟨closure_mono (Set.image_mono (show pos ⊆ active Set.univ from fun q p => ⟨trivial,p⟩)) e.1,?_⟩
  intro a h
  have trust : safe (domain a) := fun q p => sound a q ((agrees _ _).mp p)
  have sub : win a ⊆ accepts (domain a) := fun q ok => (agrees _ _).mpr ok
  exact incompatible _ (poly a) trust e.2 (closure_mono (Set.image_mono sub) h)

/-- Exact price for insisting that one and the same point serve as a
verified-search obstruction and a decision boundary. No total search
lower bound has been assumed. -/
theorem gap : (∃ z, hard Set.univ z ∧ ¬Exceptional z) ↔
    ∃ A ∈ P, safe A ∧ ∀ f, ∃ q, packed q ∈ A ∧ ¬good f q := by
  constructor
  · rintro ⟨z,h,no⟩
    have positive : z ∈ side pos := closure_mono (Set.image_mono
      (show active Set.univ ⊆ pos from fun _ q => q.2)) h.1
    obtain ⟨k,ok⟩ := only_yes positive no
    refine ⟨_,cylinderP z k,ok,fun f => ?_⟩
    obtain ⟨q,_,_,bad,eq⟩ := NoRepair.nearby h {f} k
    exact ⟨q,eq k le_rfl,bad _ (Finset.mem_singleton_self _)⟩
  · rintro ⟨A,hp,trust,missing⟩
    have each : ∀ f, ∃ q ∈ accepts A, yes q ∧ ¬good f q := by
      intro f;obtain ⟨q,hit,bad⟩ := missing f
      exact ⟨q,hit,trust q hit,bad⟩
    obtain ⟨z,h⟩ := (NoRepair.exchange _).mp each
    have positive : z ∈ side (active Set.univ) := closure_mono (Set.image_mono
      (show active (accepts A) ⊆ active Set.univ from fun _ q => ⟨trivial,q.2⟩)) h.1
    have patch : z ∈ side (accepts A) := closure_mono (Set.image_mono
      (show active (accepts A) ⊆ accepts A from fun _ q => q.1)) h.1
    exact ⟨z,⟨positive,h.2⟩,fun e => incompatible _ hp trust e.2 patch⟩
end
end TwoCores
