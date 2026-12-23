import CubeCopySwitch

/-! Global choice with consistency under restriction. At each stage
stop at a complete witness if possible, otherwise prefer extension
by true. The budget may be different for the two presentations. -/
namespace KnotRoundTrip.Next.Saturation.Canonical
open Complexity BarrierRoundTrip ReturnSearch
open scoped Classical
noncomputable section
variable {L : Language} {q : Polynomial ℕ} {x y s : W} {n m : ℕ}

def pick (q : Polynomial ℕ) (L : Language) (x s : W) (n : ℕ) :=
  pairSnd ((step q L)^[n] (pair x s))
def first (q : Polynomial ℕ) (L : Language) (x : W) := pick q L x [] (q.eval x.length)

theorem fast (e : Complexity.P=Complexity.NP) (q : Polynomial ℕ) (h : L∈Complexity.P) :
    first q L∈FP := by
  have run := iterate_mem_FP_of_step_le (step_fp e q h)
    (mem_FP_pair id_mem_FP (constFn_mem_FP [])) (polyRulerFn_mem_FP q id_mem_FP) 1
    (fun z n _ => by
      rw [Function.iterate_succ_apply']
      unfold step
      split
      · exact Nat.le_succ _
      · simp)
  exact mem_FP_of_eq (mem_FP_comp run pairSnd_mem_FP) fun s => by
    simp only [Function.comp_apply,first,pick,polyRuler_length,id_eq]

theorem valid_value (available : ∃ c, valid q L x c) :
    valid q L x (first q L x) := by
  obtain ⟨c,h⟩ := available
  exact ReturnSearch.finish x [] _ ⟨c,h,List.nil_prefix⟩ (by simp)

theorem stop (yes : pair x s∈L) : pick q L x s n=s := by
  have h : step q L (pair x s)=pair x s := ite_eq_left yes
  rw [pick,Function.iterate_fixed h,pairSnd_pair]

def bit (q : Polynomial ℕ) (L : Language) (x s : W) := nextBit q L (pair x s)
theorem extend (no : pair x s∉L) (n : ℕ) :
    pick q L x s (n+1)=pick q L x (s++[bit q L x s]) n := by
  have val : step q L (pair x s)=pair x (s++[bit q L x s]) := by
    rw [step,ite_eq_right no]
    exact List.append_assoc _ _ _
  rw [pick,Function.iterate_succ_apply,val,pick]

theorem contains (q : Polynomial ℕ) (L : Language) (x s : W) (n : ℕ) :
    s <+: pick q L x s n := by
  induction n generalizing s with
  | zero =>
    rw [pick,Function.iterate_zero_apply,pairSnd_pair]
  | succ n ih =>
    by_cases e : pair x s∈L
    · rw [stop e]
    rw [extend e]
    exact List.IsPrefix.trans (List.prefix_append _ _) (ih _)

theorem branch (q : Polynomial ℕ) (L : Language) (x s : W) :
    bit q L x s=true ↔ live q L x (s++[true]) := by
  have eq : pair x s++[true]=pair x (s++[true]) := List.append_assoc .. 
  simp only [bit,nextBit,decide_eq_true_eq,eq,ext,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem consistent
    (sub : ∀ c, pair y c∈L → pair x c∈L)
    (bound : ∀ c, valid q L y c → valid q L x c)
    (kept : valid q L y (pick q L x s n))
    (fuel : q.eval y.length ≤ s.length+m) :
    pick q L y s m=pick q L x s n := by
  induction n generalizing s m with
  | zero =>
    have h : pick q L x s 0=s := by rw [pick,Function.iterate_zero_apply,pairSnd_pair]
    rw [h] at kept ⊢
    exact stop kept.2
  | succ n ih =>
    by_cases hit : pair x s∈L
    · rw [stop hit] at kept ⊢
      exact stop kept.2
    have other : pair y s∉L := fun a => hit (sub _ a)
    rw [extend hit] at kept ⊢
    have u := contains q L x (s++[bit q L x s]) n
    have same : bit q L y s=bit q L x s := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro b
        obtain ⟨v,t,e⟩ := (branch ..).mp b
        exact (branch ..).mpr ⟨v,bound _ t,e⟩
      intro b
      rw [b] at u
      rw [b] at kept
      exact (branch ..).mpr ⟨_,kept,u⟩
    cases m with
    | zero =>
      have k := u.length_le.trans kept.1
      rw [List.length_append,List.length_singleton] at k
      omega
    | succ m =>
      rw [extend other,same]
      exact ih kept (by simp;omega)

theorem restriction (sub : ∀ c, pair y c∈L → pair x c∈L)
    (bound : ∀ c, valid q L y c → valid q L x c)
    (kept : valid q L y (first q L x)) : first q L y=first q L x :=
  consistent sub bound kept (by simp)

end
end KnotRoundTrip.Next.Saturation.Canonical
