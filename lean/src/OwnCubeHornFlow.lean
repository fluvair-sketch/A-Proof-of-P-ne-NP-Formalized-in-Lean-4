import OwnCubeHornFlowData

/-! Duplicating a premise preserves it across one layer. Intersecting
    two available premises doubles the number of coordinates that can
    be simultaneously set to false. -/
namespace CoastlineQ.Own.Cube.Flow
open scoped Classical
section
variable {ι : Type} {f : ℕ → (ι → Bool) → Bool} {D h k : ℕ}

theorem advance (law : Rule f D) {s t : ℕ} (le : s≤t) (limit : t≤D)
    {a : ι → Bool} (start : f s a=true) : f t a=true := by
  induction t,le using Nat.le_induction with
  | base => exact start
  | succ t _ ih =>
    have yes := ih (by omega)
    exact law t limit a a a (fun _ both => both.1) ⟨yes,yes⟩

theorem eliminate (law : Rule f D) (time : h+k≤D)
    (many : ∀ i, ∃ t≤h, ∃ a, f t a=true ∧ a i=false)
    (top : f 0 (fun _ => true)=true) (S : Finset ι) (size : S.card≤2^k) :
    ∃ a, f (h+k) a=true ∧ ∀ i∈S, a i=false := by
  induction k generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨_,advance law (Nat.zero_le _) time top,by simp⟩
    obtain ⟨t,early,a,yes,off⟩ := many i
    refine ⟨a,advance law early time yes,fun j hj => ?_⟩
    have eq := Finset.card_le_one.mp (show S.card≤1 from size) j hj i hi
    exact eq.symm ▸ off
  | succ k ih =>
    rw [pow_succ] at size
    obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq (min_le_left S.card (2^k))
    have rest : (S \ T).card ≤ 2^k := by
      rw [Finset.card_sdiff_of_subset sub,card]
      omega
    have earlier : h+k≤D := by omega
    obtain ⟨a,yes,left⟩ := ih earlier T (card.trans_le (min_le_right ..))
    obtain ⟨b,also,right⟩ := ih earlier (S \ T) rest
    refine ⟨fun i => a i && b i,law (h+k) (by omega) a b _
      (fun _ pair => Bool.and_eq_true_iff.mpr pair) ⟨yes,also⟩,fun i inside => ?_⟩
    change (a i && b i)=false
    by_cases mem : i∈T
    · rw [left i mem,Bool.false_and]
    rw [right i (Finset.mem_sdiff.mpr ⟨inside,mem⟩),Bool.and_false]

end

theorem force {ι : Type} [Fintype ι] {f : ℕ → (ι → Bool) → Bool} {D h k : ℕ}
    (law : Rule f D) (time : h+k≤D)
    (size : Fintype.card ι ≤ 2^k)
    (many : ∀ i, ∃ t≤h, ∃ a, f t a=true ∧ a i=false)
    (top : f 0 (fun _ => true)=true) :
    f D (fun _ => false)=true := by
  obtain ⟨a,yes,off⟩ := eliminate law time many top Finset.univ (by simpa using size)
  have eq : a=(fun _ => false) := funext fun i => off i (Finset.mem_univ i)
  rw [eq] at yes
  exact advance law time le_rfl yes

end CoastlineQ.Own.Cube.Flow
#print axioms CoastlineQ.Own.Cube.Flow.eliminate
#print axioms CoastlineQ.Own.Cube.Flow.force
