import FenceCount

/-! Partition every clique at the last group. Both cardinalities
and signs multiply with no extra multiplicities. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {m i j k : ℕ} {u v : Data} {G : Graph}

variable {a b s : Cell}

theorem near (h : a∈ordinary m) (j) (l : j∈a) : group j < m := by
  have f := (member.mp h).1 j l
  unfold group;omega
theorem far (h : b∈block m) (j) (l : j∈b) : group j=m := by
  have f := (zone h).1 j l
  unfold group;omega

theorem different (h : a∈ordinary m) (q : b∈block m) : Disjoint a b := by
  exact disjoint_left.mpr fun j l r => (near h j l).ne (far q j r)
theorem more (h : a∈ordinary m) (q : b∈block m) : a∪b∈ordinary (m+1) := by
  obtain ⟨l,r⟩ := member.mp h
  obtain ⟨u,t⟩ := zone q
  rw [member]
  constructor
  · intro i k
    rcases mem_union.mp k with y|y
    · have := l _ y;omega
    have := u _ y;omega
  intro i a1 j b1 e k
  rcases mem_union.mp a1 with p|p <;> rcases mem_union.mp b1 with v|v
  · exact r _ p _ v e k
  · have := near h i p;have := far q j v;omega
  · have := far q i p;have := near h j v;omega
  exact t _ p _ v e

def cut (m : ℕ) (s : Cell) := (s.filter (fun i => i≤4*m),s.filter (fun i => 4*m < i))
theorem split_ok (p : s∈ordinary (m+1)) : cut m s∈ordinary m ×ˢ block m := by
  obtain ⟨a,b⟩ := member.mp p
  refine mem_product.mpr ⟨member.mpr ⟨fun i t => ⟨(a _ (mem_filter.mp t).1).1,
     (mem_filter.mp t).2⟩,fun i l j r => b _ (mem_filter.mp l).1 _ (mem_filter.mp r).1⟩,
     zone_back ?_ ?_⟩
  · intro i h
    obtain ⟨u,f⟩ := mem_filter.mp h
    have := a i u
    exact ⟨f,by omega⟩
  intro i t j k e
  obtain ⟨u,f⟩ := mem_filter.mp t
  obtain ⟨v,g⟩ := mem_filter.mp k
  have := a i u;have := a j v
  exact b _ u _ v e (by unfold group;omega)

theorem cut_back (p : a∈ordinary m) (q : b∈block m) : cut m (a∪b)=(a,b) := by
  apply Prod.ext
  · ext i
    have l (h : i∈a) := (member.mp p).1 _ h
    have r (h : i∈b) := (zone q).1 _ h
    simp only [cut,mem_filter,mem_union]
    exact ⟨fun e => e.1.resolve_right (fun v => (r v).1.not_ge e.2),fun u => ⟨.inl u,(l u).2⟩⟩
  ext i
  have l (h : i∈a) := (member.mp p).1 _ h
  have r (h : i∈b) := (zone q).1 _ h
  simp only [cut,mem_filter,mem_union]
  exact ⟨fun e => e.1.resolve_left (fun v => e.2.not_ge (l v).2),fun u => ⟨.inr u,(r u).1⟩⟩

theorem product (m : ℕ) : sum (ordinary (m+1))=sum (ordinary m)*sum (block m) := by
  unfold sum
  rw [sum_mul_sum,←Finset.sum_product']
  symm
  apply sum_bij' (fun p _ => p.1∪p.2) (fun s _ => cut m s)
  · exact fun _ h => more (mem_product.mp h).1 (mem_product.mp h).2
  · exact fun _ h => split_ok h
  · exact fun _ h => cut_back (mem_product.mp h).1 (mem_product.mp h).2
  · intro s _
    ext i
    simp only [cut,mem_union,mem_filter]
    exact ⟨fun e => e.elim And.left And.left,fun v => (le_or_gt i (4*m)).imp
       (fun e => ⟨v,e⟩) (fun e => ⟨v,e⟩)⟩
  exact fun _ h => (signed (different (mem_product.mp h).1 (mem_product.mp h).2)).symm

theorem growth (m : ℕ) : sum (ordinary m)=(-2:ℤ)^m := by
  induction m with
  | zero =>
    have h : ordinary 0={∅} := by
      ext s
      rw [member,mem_singleton]
      refine ⟨fun p => eq_empty_iff_forall_notMem.mpr fun i t => ?_,?_⟩
      · have := p.1 i t;omega
      rintro rfl;simp [allowed]
    rw [h];simp [sum,sign]
  | succ k ih => rw [product,block_sum,ih,pow_succ]

theorem same_chi (h : same m u v) : chi (graph m u v)=2-(-2:ℤ)^m := by
  have n : ({0}:Cell)∉ordinary m := fun u =>
    (lt_irrefl 0) ((member.mp u).1 0 (mem_singleton_self _)).1
  rw [chi,diagonal h,sum,sum_insert n]
  change 1-(sign {0}+sum (ordinary m))=_
  rw [growth];simp [sign];ring

end
end KnotRoundTrip.Next.Fence
