import OwnWindow

/-! Cost of a watched-cell calendar in terms of actual changes. The
specified set of potentially active ticks can overlap the observation
window arbitrarily. Only its intersection with the window is charged. -/
namespace CoastlineQ.Own.Changes
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
open Quant.Early
open scoped Classical
noncomputable section

private def point (ink : ℕ → Writable → Γ) (j : ℕ) (a : Writable) : Span :=
  ⟨j,j,a,ink j a⟩

private def extend (ink : ℕ → Writable → Γ) (H : ℕ) (e : Span) : Span :=
  if e.hi=H ∧ ink (H+1) e.cell=ink H e.cell then {e with hi:=H+1} else e

/-- Each watched cell opens one record at zero and one additional
record for each change of value. A write of the old value costs none. -/
theorem exact_size (H : ℕ) (watch : Finset Writable) (ink : ℕ → Writable → Γ)
    (few : ∀ j<H, (changes watch ink j).card ≤ 2) :
    ∃ E, Calendar H watch ink E ∧
      E.length = watch.card + ∑ j ∈ Finset.range H, (changes watch ink j).card := by
  induction H with
  | zero =>
    refine ⟨watch.toList.map (point ink 0),⟨by simp,?_,?_⟩,by simp⟩
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      refine ⟨le_rfl,le_rfl,Finset.mem_toList.mp ha,?_⟩
      intro j _ hj
      rw [Nat.eq_zero_of_le_zero hj]
      rfl
    · intro j hj a ha
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact ⟨_,List.mem_map_of_mem (Finset.mem_toList.mpr ha),rfl,le_rfl,le_rfl⟩
  | succ H ih =>
    obtain ⟨E,old,tally⟩ := ih fun j lt => few j (by omega)
    let fresh := (changes watch ink H).toList.map (point ink (H+1))
    let L := E.map (extend ink H) ++ fresh
    have before (e : Span) (mem : e ∈ E) : extend ink H e ∈ L :=
      List.mem_append_left _ (List.mem_map_of_mem mem)
    have opened (a : Writable) (mem : a ∈ changes watch ink H) : point ink (H+1) a ∈ L :=
      List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr mem))
    have exactLen : L.length = watch.card + ∑ j ∈ Finset.range (H+1), (changes watch ink j).card := by
      rw [Finset.sum_range_succ]
      simp only [L,fresh,List.length_append,List.length_map,Finset.length_toList,tally,Nat.add_assoc]
    refine ⟨L,⟨?_,?_,?_⟩,exactLen⟩
    · have m := few H (Nat.lt_succ_self H)
      have n := old.size
      simp only [L,fresh,List.length_append,List.length_map,Finset.length_toList]
      omega
    · intro e he
      rcases List.mem_append.mp he with earlier|later
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp earlier
        obtain ⟨valid,limit,member,value⟩ := old.sound s hs
        rw [extend]
        split
        · rename_i openEnd
          have top := openEnd.1
          refine ⟨show s.lo ≤ H+1 by omega,le_rfl,member,?_⟩
          intro j lo hi
          change s.lo ≤ j at lo
          change j ≤ H+1 at hi
          change ink j s.cell = s.letter
          by_cases last : j=H+1
          · rw [last,openEnd.2]
            exact value _ (by omega) (by omega)
          exact value _ lo (by omega)
        · exact ⟨valid,by omega,member,value⟩
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp later
        have member := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
        refine ⟨le_rfl,le_rfl,member,?_⟩
        intro j lo hi
        rw [le_antisymm hi lo]
        rfl
    · intro j le a mem
      by_cases last : j=H+1
      · subst j
        by_cases same : ink (H+1) a = ink H a
        · obtain ⟨e,he,cell,lo,hi⟩ := old.cover H le_rfl a mem
          have endAt := le_antisymm (old.sound e he).2.1 hi
          have keep : e.hi=H ∧ ink (H+1) e.cell=ink H e.cell := ⟨endAt,by rw [cell,same]⟩
          refine ⟨_,before e he,?_⟩
          rw [extend,ite_eq_left keep]
          exact ⟨cell,lo.trans (Nat.le_succ _),le_rfl⟩
        · exact ⟨_,opened a (Finset.mem_filter.mpr ⟨mem,same⟩),rfl,le_rfl,le_rfl⟩
      obtain ⟨e,he,cell,lo,hi⟩ := old.cover j (by omega) a mem
      refine ⟨_,before e he,?_⟩
      rw [extend]
      split
      · exact ⟨cell,lo,le⟩
      · exact ⟨cell,lo,hi⟩

/-- Only the watched cells have to be constant outside S. -/
theorem counted_on (H : ℕ) (U : Finset Writable) (data : ℕ → Writable → Γ) (S : Finset ℕ)
    (few : ∀ j<H, (U.filter (fun a => data (j+1) a ≠ data j a)).card ≤ 2)
    (still : ∀ j<H, j∉S → ∀ a ∈ U, data (j+1) a = data j a) :
    ∃ E, Calendar H U data E ∧ E.length ≤ U.card + 2*(S ∩ Finset.range H).card := by
  obtain ⟨E,valid,tally⟩ := exact_size H U data few
  refine ⟨E,valid,?_⟩
  rw [tally]
  apply Nat.add_le_add_left
  calc
    ∑ j ∈ Finset.range H, (changes U data j).card ≤
        ∑ j ∈ Finset.range H, (if j∈S then 2 else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      have lt := Finset.mem_range.mp hj
      split
      · exact few j lt
      · rename_i off
        have zero : changes U data j = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨mem,diff⟩ := Finset.mem_filter.mp ha
          exact diff (still j lt off a mem)
        rw [zero,Finset.card_empty]
    _ = 2*(S ∩ Finset.range H).card := by
      have overlap : (Finset.range H).filter (fun j => j∈S) = S ∩ Finset.range H := by
        ext j
        rw [Finset.mem_filter,Finset.mem_inter,and_comm]
      rw [←Finset.sum_filter,overlap,Finset.sum_const,smul_eq_mul,Nat.mul_comm]

theorem counted (H : ℕ) (U : Finset Writable) (data : ℕ → Writable → Γ) (S : Finset ℕ)
    (few : ∀ j<H, (U.filter (fun a => data (j+1) a ≠ data j a)).card≤2)
    (still : ∀ j<H, j∉S → data (j+1)=data j) :
    ∃ E, Calendar H U data E ∧ E.length≤U.card+2*S.card := by
  obtain ⟨E,valid,bound⟩ := counted_on H U data S few
    (fun j lt off a _ => congrFun (still j lt off) a)
  have smaller : (S ∩ Finset.range H).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  exact ⟨E,valid,by omega⟩

end
end CoastlineQ.Own.Changes
#print axioms CoastlineQ.Own.Changes.exact_size
#print axioms CoastlineQ.Own.Changes.counted_on
#print axioms CoastlineQ.Own.Changes.counted
