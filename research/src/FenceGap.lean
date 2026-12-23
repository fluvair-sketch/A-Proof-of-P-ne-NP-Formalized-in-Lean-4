import FenceProduct

/-! A cone pairs every face not containing the apex with its
extension by that vertex, so the alternating sum is zero.
The diagonal discrepancy grows exponentially in the number of groups. -/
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


theorem cone_chi (p : cone G i) : chi G=1 := by
  let T := (faces G).filter (fun s => i∉s)
  have e : faces G=T∪T.image (insert i) := by
    ext s
    rw [mem_union,mem_image]
    constructor
    · intro a
      by_cases b : i∈s
      · obtain ⟨l,m⟩ := in_clique.mp a
        right
        have f := erase_subset i s
        exact ⟨s.erase i,mem_filter.mpr ⟨in_clique.mpr
          ⟨fun _ v => l _ (f v),fun _ t _ v => m _ (f t) _ (f v)⟩,notMem_erase _ _⟩,
          insert_erase b⟩
      exact .inl (mem_filter.mpr ⟨a,b⟩)
    rintro (t|⟨a,v,rfl⟩)
    · exact (mem_filter.mp t).1
    obtain ⟨l,m⟩ := in_clique.mp (mem_filter.mp v).1
    refine in_clique.mpr ⟨fun j u => (mem_insert.mp u).elim (fun h => h.symm ▸ p.1) (l _),
      fun j u k w => ?_⟩
    rcases mem_insert.mp u with rfl|a
    · exact (p.2 _).1
    rcases mem_insert.mp w with rfl|b
    · exact (p.2 _).2
    exact m _ a _ b
  have d : Disjoint T (T.image (insert i)) := by
    apply disjoint_left.mpr
    intro s t u
    obtain ⟨a,_,rfl⟩ := mem_image.mp u
    exact (mem_filter.mp t).2 (mem_insert_self _ _)
  have f : Set.InjOn (fun s : Cell => insert i s) (T : Set Cell) := by
    intro a l b m h
    simpa only [erase_insert (mem_filter.mp l).2,erase_insert (mem_filter.mp m).2]
      using congrArg (fun s : Cell => erase s i) h
  rw [chi,e,sum,sum_union d,sum_image f,←sum_add_distrib,sum_eq_zero,sub_zero]
  intro s t
  rw [sign,sign,card_insert_of_notMem (mem_filter.mp t).2,pow_succ];ring

theorem off_chi (h : ¬same m u v) : chi (graph m u v)=1 := by
  obtain ⟨_,t⟩ := opened h;exact cone_chi t

theorem loss (m : ℕ) (u : Data) : 2^m ≤ (chi (graph m u u)-1).natAbs+1 := by
  rw [same_chi (show same m u u from fun _ _ => rfl)]
  have t := Int.natAbs_sub_le (1-(-2:ℤ)^m) 1
  rw [sub_right_comm,sub_self,zero_sub,Int.natAbs_neg,Int.natAbs_pow] at t
  rw [show 2-(-2:ℤ)^m-1=1-(-2:ℤ)^m from by ring]
  exact t

theorem unequal (a : 0<m) (e : same m u v) : chi (graph m u v)≠1 := by
  rw [same_chi e]
  intro h
  have j : (-2:ℤ)^m=1 := by omega
  have k := congrArg Int.natAbs j
  rw [Int.natAbs_pow] at k
  exact (Nat.one_lt_two_pow a.ne').ne' k

theorem test (a : 0<m) (u v : Data) : chi (graph m u v)≠1 ↔ same m u v :=
  ⟨fun g => Classical.byContradiction fun h => g (off_chi h),unequal a⟩

end
end KnotRoundTrip.Next.Fence
