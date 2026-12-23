import FWShoreNative

/-! Substitution acts on facts, not on a list of already passed rows.
    A relation is given by the actual pairs that must receive the same
    value. We take closure under the pair identifications and all original
    transition implications. No assumption of uniqueness of a source. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant
open scoped Classical
noncomputable section

abbrev Links := Finset (Bits × Bits)
def respects (R : Links) (U : Set Bits) : Prop :=
  ∀ p ∈ R, p.1 ∈ U ↔ p.2 ∈ U

def sound (P : Packet) (R : Links) (U : Set Bits) : Prop :=
  FullStable P U ∧ respects R U ∧ Disjoint U (banned P)

def least (P : Packet) (R : Links) : Set Bits :=
  {x | ∀ U, FullStable P U → respects R U → x ∈ U}

def safe (P : Packet) (R : Links) := Disjoint (least P R) (banned P)

variable {P : Packet} {R S : Links} {U : Set Bits} {x y : Bits}

theorem below (s : FullStable P U) (r : respects R U) : least P R ⊆ U :=
  fun _ h => h U s r

theorem closed (P : Packet) (R : Links) : FullStable P (least P R) :=
  fun _ h _ s r => s (mono P (below s r) h)

theorem respects_least (P : Packet) (R : Links) : respects R (least P R) := by
  intro p h
  exact ⟨fun a V s r => (r p h).mp (a V s r),fun a V s r => (r p h).mpr (a V s r)⟩

theorem feasible : safe P R ↔ ∃ U, sound P R U := by
  refine ⟨fun a => ⟨_,closed P R,respects_least P R,a⟩,?_⟩
  rintro ⟨V,s,r,d⟩
  exact d.mono_left (below s r)

theorem weaken (sub : R ⊆ S) (s : safe P S) : safe P R := by
  obtain ⟨V,g,r,d⟩ := feasible.mp s
  exact feasible.mpr ⟨V,g,fun p h => r p (sub h),d⟩

theorem grow (sub : R ⊆ S) : least P R ⊆ least P S :=
  below (closed P S) (fun z h => respects_least _ S z (sub h))

/-- If a new pair is the first one that destroys feasibility, one
    orientation is forced in every admissible guard of the previous stage. -/
def split (P : Packet) (R : Links) (x y : Bits) :=
  ∀ U, sound P R U → x∈U ∧ y∉U

theorem add (P : Packet) (R : Links) (x y : Bits) :
    safe P (insert (x,y) R) ↔ ∃ U, sound P R U ∧ (x∈U ↔ y∈U) := by
  rw [feasible]
  constructor
  · rintro ⟨V,g,r,d⟩
    exact ⟨V,⟨g,fun z h => r z (Finset.mem_insert_of_mem h),d⟩,
      r (x,y) (Finset.mem_insert_self ..)⟩
  rintro ⟨V,⟨g,r,d⟩,eq⟩
  refine ⟨V,g,?_,d⟩
  intro p h
  rcases Finset.mem_insert.mp h with rfl|m
  · exact eq
  exact r p m

theorem first_loss (ok : safe P R) :
    ¬safe P (insert (x,y) R) ↔ split P R x y ∨ split P R y x := by
  rw [add]
  constructor
  · intro fail
    have v : sound P R (least P R) := ⟨closed P R,respects_least P R,ok⟩
    by_cases a : x∈least P R
    · left
      intro V law
      have forced := below law.1 law.2.1 a
      exact ⟨forced,fun b => fail ⟨V,law,iff_of_true forced b⟩⟩
    have b : y∈least P R := Classical.byContradiction
      (fun b => fail ⟨_,v,iff_of_false a b⟩)
    right
    intro V law
    have forced := below law.1 law.2.1 b
    exact ⟨forced,fun h => fail ⟨V,law,iff_of_true h forced⟩⟩
  rintro (h|h) ⟨V,s,eq⟩
  · exact (h V s).2 (eq.mp (h V s).1)
  exact (h V s).2 (eq.mpr (h V s).1)

def Pivot (P : Packet) (R : Links) :=
  ∃ (S : Links) (x y : Bits), S ⊆ R ∧ (x,y) ∈ R ∧ (x,y) ∉ S ∧
    safe P S ∧ (split P S x y ∨ split P S y x)

theorem witness (start : safe P ∅) : ¬safe P R ↔ Pivot P R := by
  constructor
  · induction R using Finset.induction_on with
    | empty => exact fun n => (n start).elim
    | @insert p R fresh ih =>
      intro loss
      by_cases ok : safe P R
      · obtain ⟨x,y⟩ := p
        exact ⟨R,x,y,Finset.subset_insert ..,Finset.mem_insert_self ..,fresh,ok,
          (first_loss ok).mp loss⟩
      obtain ⟨D,x,y,sub,mem,absent,h,k⟩ := ih ok
      exact ⟨D,x,y,sub.trans (Finset.subset_insert ..),Finset.mem_insert_of_mem mem,absent,h,k⟩
  rintro ⟨D,x,y,sub,mem,_,h,k⟩ ok
  exact (first_loss h).mpr k (weaken (Finset.insert_subset mem sub) ok)

/- A single new fact, with the previous identifications unchanged,
   must suffice to reach a forbidden conclusion on the rejected side. -/
def seeded (P : Packet) (R : Links) (y : Bits) : Set Bits :=
  {z | ∀ U, FullStable P U → respects R U → y∈U → z∈U}

theorem pinned (ok : safe P R) :
    split P R x y ↔ x∈least P R ∧ ∃ z, z∈seeded P R y ∧ z∈banned P := by
  constructor
  · intro law
    refine ⟨(law _ ⟨closed P R,respects_least P R,ok⟩).1,?_⟩
    by_contra! h
    have live : y∈seeded P R y := fun _ _ _ hb => hb
    have stable : FullStable P (seeded P R y) := by
      intro z m V a r t
      exact a (mono P (show seeded P R y ⊆ V from fun _ j => j _ a r t) m)
    have same : respects R (seeded P R y) := by
      intro p m
      exact ⟨fun g V a r t => (r p m).mp (g _ a r t),
        fun g V a r t => (r p m).mpr (g _ a r t)⟩
    have good : Disjoint (seeded P R y) (banned P) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      exact h z hz hz'
    exact (law _ ⟨stable,same,good⟩).2 live
  rintro ⟨a,z,m,ban⟩ V ⟨g,r,d⟩
  exact ⟨a V g r,fun hy => Set.disjoint_left.mp d (m V g r hy) ban⟩

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.feasible
#print axioms FinalWeave.ShoreGuard.first_loss
#print axioms FinalWeave.ShoreGuard.witness
#print axioms FinalWeave.ShoreGuard.pinned
