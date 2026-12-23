import Palette
import FirstLoss

/-! # Recovering by a bounded number of program changes

The shield accepts only if a checked witness or a sound finite-level positive
class can be reached. A player can change its entire policy at each round.
No claim of polynomial cost in the variable level or number of rounds is made.
-/
namespace Shield
open PNP LivePairs FixedTests OnePoint LiveFork Palette Recovery Complexity
open scoped Classical
noncomputable section

def cover (k : ℕ) : ℕ → Language
  | 0 => {z | z ∈ done ∨ z ∈ safe k}
  | n+1 => Round (menu k) (cover k n)

theorem poly (k n : ℕ) : cover k n ∈ P := by
  induction n with
  | zero =>
    have x : FPPred (fun z => z ∈ done) := exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
    have y : FPPred (fun z => z ∈ safe k) := exists_decisionFn_of_mem_P (safeP k)
    exact FPPred.mem_P (x.or y)
  | succ n ih => exact round_poly (menu k) (legal k) (cover k n) ih

theorem pass {k n : ℕ} {z : Word} {H : Language} (mem : H ∈ menu k)
    (h : ∃ i, i ≤ (pairFst z).length + 1 ∧
      ((pulse H)^[i] z ∈ cover k n ∨ ∃ b : Bool, (pulse H)^[i] z ++ [b] ∈ cover k n)) :
    z ∈ cover k (n+1) := Or.inr ⟨H,mem,h⟩

theorem inclusive (k n : ℕ) : safe k ⊆ cover k n := by
  intro z hz
  induction n with
  | zero => exact Or.inr hz
  | succ n ih => exact pass (covers k (fun _ => false)) ⟨0,Nat.zero_le _,Or.inl ih⟩

theorem ordinary (k n : ℕ) : Win (menu k) n ⊆ cover k n := by
  induction n with
  | zero => exact fun _ h => Or.inl h
  | succ n ih =>
    intro z h
    rcases (win_succ _ _ _).mp h with done | ⟨H,mem,i,le,e⟩
    · exact Or.inl done
    apply pass mem
    refine ⟨i,le,?_⟩
    rcases e with win | ⟨b,win⟩
    · exact Or.inl (ih win)
    · exact Or.inr ⟨b,ih win⟩

theorem sound (k n : ℕ) (q : Query) (h : packed q ∈ cover k n) : yes q := by
  induction n generalizing q with
  | zero =>
    rcases h with w|safeQ
    · exact ⟨_,(mem_pairLang_pair SAT.ThreeSAT.Witness _ _).mp w,List.prefix_rfl⟩
    · exact safe_sound k q safeQ
  | succ n ih =>
    rcases h with w|⟨H,_,i,_,e⟩
    · exact ⟨_,(mem_pairLang_pair SAT.ThreeSAT.Witness _ _).mp w,List.prefix_rfl⟩
    obtain ⟨p,pre,eq⟩ := FirstLoss.extension H i q
    rw [eq] at e
    obtain ⟨p',prefixQ,reachable⟩ : ∃ p' : Word, q.2 <+: p' ∧ pair q.1 p' ∈ cover k n := by
      rcases e with e | ⟨b,e⟩
      · exact ⟨p,pre,e⟩
      · refine ⟨p++[b],pre.trans (List.prefix_append _ _),?_⟩
        rw [show pair q.1 p ++ [b] = pair q.1 (p ++ [b]) from List.append_assoc _ _ _] at e
        exact e
    obtain ⟨w,hw,hp⟩ := ih (q.1,p') reachable
    exact ⟨w,hw,prefixQ.trans hp⟩

/-- One common initial query defeats *every* sequence of at most n changes,
even if switch times and replacement bits are chosen with hindsight. -/
theorem start {z : Point} (hz : Exceptional z) (k n j : ℕ) :
    ∃ q, yes q ∧ packed q ∉ cover k n ∧ ∀ i ≤ j, profile q i = z i :=
  Palette.avoid hz j _ (poly k n) (sound k n)

/-- A failed round forces the opposite next bit. The current error parent
and corrected child both remain outside the previous shield. The iteration
count witnesses the actual route followed by the policy before the error. -/
theorem play {k n : ℕ} (q : Query) (live : yes q) (bad : packed q ∉ cover k (n+1))
    (d : Table) :
    ∃ (p : Word) (b : Bool) (i : ℕ), i ≤ q.1.length+1 ∧
      (pulse (test k d))^[i] (packed q) = pair q.1 p ∧ q.2 <+: p ∧
      Forced (q.1,p) b ∧ d (view k (q.1,p)) ≠ b ∧
      yes (q.1,p++[b]) ∧ pair q.1 (p++[b]) ∉ cover k n ∧
      pair q.1 p ∉ cover k n := by
  have miss : packed q ∉ Win (menu k) (n+1) := fun e => bad (ordinary _ _ e)
  obtain ⟨p,b,i,le,e,pre,force,wrong,childLive,_⟩ :=
    FirstLoss.trace (menu k) n q live miss (test k d) (covers k d)
  have eq : (decide (pair q.1 p ∈ test k d)) = d (view k (q.1,p)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    rfl
  rw [eq] at wrong
  have dist : i ≤ (pairFst (packed q)).length + 1 := by simpa only [packed,pairFst_pair] using le
  refine ⟨p,b,i,le,e,pre,force,wrong,childLive,?_,?_⟩
  · intro rescued
    apply bad
    apply pass (covers k d)
    refine ⟨i,dist,Or.inr ⟨b,?_⟩⟩
    rw [e]
    exact (List.append_assoc (delimit q.1) p [b]).symm ▸ rescued
  · intro rescued
    apply bad
    apply pass (covers k d)
    exact ⟨i,dist,Or.inl (e.symm ▸ rescued)⟩
end
end Shield
