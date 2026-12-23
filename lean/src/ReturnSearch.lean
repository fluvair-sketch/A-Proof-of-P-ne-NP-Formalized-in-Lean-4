import BoardEnd

/-! Search, not only decision, for the bounded second-level statement.
The original input is kept in every query. Stop on a valid shorter word
instead of assuming that certificates can always be padded. -/
namespace BarrierRoundTrip.ReturnSearch
open Complexity
open Board (W prefix_fp)
open scoped Classical
noncomputable section

def valid (p : Polynomial ℕ) (L : Language) (x w : W) :=
  w.length ≤ p.eval x.length ∧ pair x w ∈ L

def live (p : Polynomial ℕ) (L : Language) (x s : W) :=
  ∃ w, valid p L x w ∧ s <+: w

def ext (p : Polynomial ℕ) (L : Language) : Language :=
  {z | live p L (pairFst z) (pairSnd z)}

theorem live_NP (p : Polynomial ℕ) {L : Language} (h : L ∈ P) : ext p L ∈ NP := by
  let V : Language := {t | valid p L (pairFst (pairFst t)) (pairSnd t) ∧
    pairSnd (pairFst t) <+: pairSnd t}
  have hx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hs := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have test : FPPred (fun z => z ∈ L) := exists_decisionFn_of_mem_P h
  have length := FPPred.le (UnaryFn.length pairSnd_mem_FP)
    (UnaryFn.length (polyRulerFn_mem_FP p hx))
  have ok : V ∈ P := FPPred.mem_P (((length.of_iff (fun _ => by
    simp only [polyRuler_length,Function.comp_apply])).and
    (test.comp (mem_FP_pair hx pairSnd_mem_FP))).and (prefix_fp hs pairSnd_mem_FP))
  obtain ⟨b,bound⟩ := Cobham.output_length_poly_of_mem_FP (polyRulerFn_mem_FP p pairFst_mem_FP)
  apply mem_NP_of_poly_witness b ok
  · intro z w hw
    have le := hw.1.1
    simp only [pairFst_pair,pairSnd_pair] at le
    have rhs := bound z
    rw [polyRuler_length] at rhs
    exact le.trans rhs
  · intro z
    simp only [ext,live,V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

def nextBit (p : Polynomial ℕ) (L : Language) (t : W) :=
  decide (t ++ [true] ∈ ext p L)

def step (p : Polynomial ℕ) (L : Language) (t : W) : W :=
  if t ∈ L then t else t ++ [nextBit p L t]

theorem step_fp (equal : P = NP) (p : Polynomial ℕ) {L : Language} (h : L ∈ P) :
    step p L ∈ FP := by
  have go : ext p L ∈ P := equal.symm ▸ live_NP p h
  have terminal : FPPred (fun t => t ∈ L) := exists_decisionFn_of_mem_P h
  have test : FPPred (fun t => t ∈ ext p L) := exists_decisionFn_of_mem_P go
  have flag := test.comp (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP [true]))
  exact terminal.ite_mem_FP id_mem_FP (Cobham.appendFn_mem_FP id_mem_FP flag.flag_mem_FP)

theorem choose_next {p : Polynomial ℕ} {L : Language} {x s : W}
    (alive : live p L x s) (more : pair x s ∉ L) :
    live p L x (s ++ [nextBit p L (pair x s)]) := by
  have eq : pair x s ++ [true] = pair x (s ++ [true]) := List.append_assoc _ _ _
  have h : nextBit p L (pair x s) = true ↔ live p L x (s ++ [true]) := by
    simp only [nextBit,decide_eq_true_eq,eq,ext,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  cases b : nextBit p L (pair x s) with
  | true => exact h.mp b
  | false =>
    obtain ⟨w,hw,t,ht⟩ := alive
    cases t with
    | nil => rw [List.append_nil] at ht; subst w; exact (more hw.2).elim
    | cons i t =>
      have l : live p L x (s ++ [i]) := ⟨w,hw,t,(List.append_assoc _ _ _).trans ht⟩
      cases i
      · exact l
      · exact (Bool.false_ne_true (b.symm.trans (h.mpr l))).elim

theorem finish {p : Polynomial ℕ} {L : Language} (x s : W) (n : ℕ)
    (alive : live p L x s) (budget : p.eval x.length ≤ s.length+n) :
    valid p L x (pairSnd ((step p L)^[n] (pair x s))) := by
  induction n generalizing s with
  | zero =>
    rw [Function.iterate_zero_apply,pairSnd_pair]
    obtain ⟨w,ok,t,ht⟩ := alive
    have len := congrArg List.length ht
    rw [List.length_append] at len
    have le := ok.1
    have empty : t=[] := List.length_eq_zero_iff.mp (by omega)
    rw [empty,List.append_nil] at ht
    exact ht.symm ▸ ok
  | succ n ih =>
    by_cases yes : pair x s ∈ L
    · have fixed : step p L (pair x s) = pair x s := ite_eq_left yes
      rw [Function.iterate_fixed fixed,pairSnd_pair]
      obtain ⟨w,h,pre⟩ := alive
      exact ⟨pre.length_le.trans h.1,yes⟩
    · have move : step p L (pair x s) = pair x (s++[nextBit p L (pair x s)]) := by
        rw [step,ite_eq_right yes]
        exact List.append_assoc _ _ _
      rw [Function.iterate_succ_apply,move]
      apply ih _ (choose_next alive yes)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem selector (equal : P = NP) (p : Polynomial ℕ) {L : Language} (h : L ∈ P) :
    ∃ F ∈ FP, ∀ x ∈ polyExistsLang p L, valid p L x (F x) := by
  have run := iterate_mem_FP_of_step_le (step_fp equal p h)
    (mem_FP_pair id_mem_FP (constFn_mem_FP [])) (polyRulerFn_mem_FP p id_mem_FP) 1
    (fun z n _ => by
      rw [Function.iterate_succ_apply']
      unfold step
      split
      · exact Nat.le_succ _
      · simp)
  refine ⟨_,mem_FP_comp run pairSnd_mem_FP,?_⟩
  rintro x ⟨w,hw⟩
  change valid p L x (pairSnd ((step p L)^[(polyRuler p x).length] (pair x [])))
  rw [polyRuler_length]
  exact finish x [] _ ⟨w,hw,List.nil_prefix⟩ (by simp)

theorem sigma_selector (equal : P = NP) (p q : Polynomial ℕ) {R : Language} (h : R ∈ P) :
    ∃ F ∈ FP, ∀ x ∈ polyExistsLang p (polyForallLang q R),
      (F x).length ≤ p.eval x.length ∧
      ∀ v : W, v.length ≤ q.eval (pair x (F x)).length → pair (pair x (F x)) v ∈ R := by
  have u : polyForallLang q R ∈ P := by
    have first : PiP 1 = P := by rw [PiP,collapse_levels equal,complClass_P]
    rw [← first,PiP_one]
    exact ⟨q,R,h,rfl⟩
  exact selector equal p u

/-- Given a positive input the actual checked board is returned. No
positive input to this per-level search is assumed to exist. -/
theorem extract (equal : P = NP) (k : ℕ) :
    ∃ F ∈ FP, ∀ x ∈ Board.language k,
      (F x).length ≤ Board.outer.eval x.length ∧
      ∀ v : W, v.length ≤ (pair x (F x)).length + 1 → Board.matrix k x (F x) v := by
  obtain ⟨F,fp,sol⟩ := sigma_selector equal Board.outer Board.inner (Board.check_P k)
  refine ⟨F,fp,fun x hx => ?_⟩
  rw [Board.stack] at hx
  exact ⟨(sol x hx).1,fun v bound => (Board.check_pair _ _ _ _).mp
    ((sol x hx).2 v (by simpa [Board.inner] using bound))⟩

/-- Recover the particular panel encoded by the selector's output.
It need not be the panel used in a proof that the input is positive. -/
theorem panel (equal : P = NP) (k : ℕ) :
    ∃ F ∈ FP, ∀ x ∈ Board.language k,
      SecondExchange.Square k (Board.root x) (Board.grid (F x)) ∧
      Board.diagonal (Board.root x) (Board.grid (F x)) (Board.cert (F x)) := by
  obtain ⟨F,fp,h⟩ := extract equal k
  refine ⟨F,fp,fun x pos => ?_⟩
  have works := (h x pos).2
  obtain ⟨_,g,w,_⟩ := works [] (Nat.zero_le _)
  refine ⟨⟨fun i => ⟨g.1 i,fun j => ⟨?_,?_⟩⟩,g.2⟩,w⟩
  · rintro ⟨v,hv⟩
    have le : v.length ≤ (Board.root x).1.length+1 :=
      SAT.ThreeSAT.witness_length_le _ _ hv.1
    have head : (Board.root x).1.length ≤ x.length := pairFst_length_le x
    have full := works v (by rw [pair_length]; omega)
    exact (full.2.2.2 i j).resolve_right (not_not.mpr hv)
  · intro eq
    subst j
    exact ⟨_,w i⟩

end
end BarrierRoundTrip.ReturnSearch

#print axioms BarrierRoundTrip.ReturnSearch.live_NP
#print axioms BarrierRoundTrip.ReturnSearch.sigma_selector
#print axioms BarrierRoundTrip.ReturnSearch.extract
#print axioms BarrierRoundTrip.ReturnSearch.panel
