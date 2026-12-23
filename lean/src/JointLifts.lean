import JointBoundary

/-! Agreement holds on every sub-budget test, even with all length
information, while a single larger P test separates these very lifts.
Both lifts are nonprincipal and supported on genuine boards. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity BarrierRoundTrip Finset Filter
open PNP.Observation (AgreeOn HasCommonBoundary)
open scoped Classical
noncomputable section
variable {L D : Language} {w : ℕ → ℕ} (q : Schedule L w)

def imitates (D : Language) := ∀ k, ∀ i j : (q.row k).A,
  (q.row k).data.input i j∈D ↔ (q.row k).data.input i j∈L

theorem nonprincipal {u : Ultrafilter (List Bool)} (t : ∀ n, tail q n∈u) :
    ∀ n, {x : List Bool | n<x.length}∈u := by
  intro n
  apply mem_of_superset (t (n+1))
  rintro x ⟨k,h,i,j,rfl⟩
  change n<((q.row k).data.input i j).length
  rw [(q.row k).data.length]
  exact lt_of_lt_of_le h (q.fits k (by omega)).1

theorem forced {u : Ultrafilter (List Bool)} (m : tail q 0∈u) (copy : imitates q D) :
    D∈u ↔ L∈u := by
  constructor
  · intro h
    apply mem_of_superset (inter_mem h m)
    rintro x ⟨v,k,_,i,j,rfl⟩
    exact (copy k i j).mp v
  intro h
  apply mem_of_superset (inter_mem h m)
  rintro x ⟨v,k,_,i,j,rfl⟩
  exact (copy k i j).mpr v

theorem uniform_shape (C : Set ℕ) :
    {x : List Bool | x.length∈C}∈observed q := by
  right
  refine ⟨0,fun k _ i j a b => ?_⟩
  simp only [Set.mem_ofPred_eq,(q.row k).data.length]

theorem escape (p : D∈P) (copy : imitates q D) :
    ∃ u v : Ultrafilter (List Bool),
    L∈u ∧ L∉v ∧ (∀ T∈light w, T∈u ↔ T∈v) ∧
    (∀ C : Set ℕ, {x : List Bool | x.length∈C}∈u ↔ {x : List Bool | x.length∈C}∈v) ∧
    (∀ n, {x : List Bool | n<x.length}∈u ∧ {x : List Bool | n<x.length}∈v) ∧
    (∀ n, tail q n∈u ∧ tail q n∈v) ∧ D∈u ∧ D∉v ∧
    PNP.Projection.project u ≠ PNP.Projection.project v := by
  obtain ⟨u,v,a,b,h,t⟩ := tails q
  have l := (forced q (t 0).1 copy).mpr a
  have r := mt (forced q (t 0).2 copy).mp b
  refine ⟨u,v,a,b,fun T e => h _ (.inl e),fun C => h _ (uniform_shape q C),
    fun n => ⟨nonprincipal q (fun j => (t j).1) n,nonprincipal q (fun j => (t j).2) n⟩,
    t,l,r,?_⟩
  intro eq
  have k : (⟨D,p⟩ : ↥P)∈PNP.Projection.project u := l
  rw [eq] at k
  exact r k

theorem sharp (p : D∈P) (copy : imitates q D) :
    HasCommonBoundary (light w) L ∧ D∉light w ∧ L∉light w ∧
    ¬HasCommonBoundary (observed q ∪ {D}) L := by
  obtain ⟨u,v,l,r,h,_,_,_,yes,no,_⟩ := escape q p copy
  refine ⟨⟨u,v,l,Ultrafilter.compl_mem_iff_notMem.mpr r,h⟩,
    fun e => no ((h _ e).mp yes),fun e => r ((h _ e).mp l),?_⟩
  rintro ⟨x,y,a,b,c⟩
  have ax : L∩Dᶜ∈observed q := by
    right
    refine ⟨0,fun k _ i j g t => ?_⟩
    simp only [Set.mem_inter_iff,Set.mem_compl_iff,copy k,and_not_self]
  have by' : D∩Lᶜ∈observed q := by
    right
    refine ⟨0,fun k _ i j g t => ?_⟩
    simp only [Set.mem_inter_iff,Set.mem_compl_iff,copy k,and_not_self]
  by_cases e : D∈x
  · have dy : D∈y := (c D (.inr rfl)).mp e
    have v := (c _ (.inl by')).mpr (inter_mem dy b)
    exact (Ultrafilter.compl_mem_iff_notMem.mp (mem_of_superset v Set.inter_subset_right)) a
  have v := (c _ (.inl ax)).mp (inter_mem a (Ultrafilter.compl_mem_iff_notMem.mpr e))
  exact (Ultrafilter.compl_mem_iff_notMem.mp b) (mem_of_superset v Set.inter_subset_left)

end
end KnotRoundTrip.Next.JointObservation
