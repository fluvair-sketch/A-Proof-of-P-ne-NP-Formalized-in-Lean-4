import Observations

/-! Arbitrary P cell verifiers and polynomially bounded existential
addresses. A second-level certificate can carry all positive cells
simultaneously. A single universally quantified string checks that
there are no omitted positive cells. No oracle is used in this file. -/
namespace BarrierRoundTrip.UniformStack
open Complexity Polynomial
open Weave.OddCube (Corner Filling)
open LocalNatural (Block total)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

abbrev W := List Bool
abbrev Rules := Corner → Corner → Language
abbrev Guesses := Corner → Corner → W
def publicRules (V : Rules) := ∀ i j, V i j ∈ P

def cells (q : Polynomial ℕ) (V : Rules) (u : W) : Block :=
  fun i j => decide (u ∈ polyExistsLang q (V i j))

def lang (f : Filling) (p q : Polynomial ℕ) (V : Rules) : Language :=
  {x | ∃ a : W, a.length ≤ p.eval x.length ∧ total f (cells q V (pair x a)) = 1}

def bit (q : Polynomial ℕ) (V : Rules) (u : W) (i j : Corner) (v : W) :=
  v.length ≤ q.eval u.length ∧ pair u v ∈ V i j

def guess (q : Polynomial ℕ) (V : Rules) (u : W) (c : Guesses) : Block :=
  fun i j => decide (bit q V u i j (c i j))
def complete (q : Polynomial ℕ) (V : Rules) (u : W) (c : Guesses) (v : W) :=
  ∀ i j, bit q V u i j v → guess q V u c i j = true

theorem enough (q : Polynomial ℕ) (V : Rules) (u : W) (c : Guesses) (b : ℕ)
    (big : q.eval u.length ≤ b) :
    (∀ v : W, v.length ≤ b → complete q V u c v) ↔ guess q V u c = cells q V u := by
  constructor
  · intro all
    funext i j
    apply Bool.eq_iff_iff.mpr
    rw [cells,decide_eq_true_eq]
    constructor
    · intro h
      rw [guess,decide_eq_true_eq] at h
      exact ⟨c i j,h⟩
    · rintro ⟨v,hv⟩
      exact all v (hv.1.trans big) i j hv
  · intro eq v _ i j h
    rw [eq]
    exact decide_eq_true ⟨v,h⟩

theorem list_exists (q : Polynomial ℕ) (V : Rules) (u : W) :
    ∃ c : Guesses, (∀ i j, (c i j).length ≤ q.eval u.length) ∧
      guess q V u c = cells q V u := by
  have one (i j : Corner) : ∃ w : W, w.length ≤ q.eval u.length ∧
      (u ∈ polyExistsLang q (V i j) → bit q V u i j w) := by
    by_cases a : u ∈ polyExistsLang q (V i j)
    · obtain ⟨w,b⟩ := a
      exact ⟨w,b.1,fun _ => b⟩
    · exact ⟨[],Nat.zero_le _,fun h => (a h).elim⟩
  choose c size ok using one
  refine ⟨c,size,?_⟩
  funext i j
  exact decide_eq_decide.mpr ⟨fun h => ⟨c i j,h⟩,ok _ _⟩

abbrev Width := Fintype.card (Corner × Corner)
def idx := Fintype.equivFin (Corner × Corner)

def store (c : Guesses) : W :=
  SecondExchange.code Width (fun t => c (idx.symm t).1 (idx.symm t).2)
def load (z : W) : Guesses := fun i j =>
  (SecondExchange.read_code_fp (idx (i,j))).choose z
theorem load_fp (i j : Corner) : (fun z => load z i j) ∈ FP :=
  (SecondExchange.read_code_fp (idx (i,j))).choose_spec.1
theorem back (c : Guesses) : load (store c) = c := by
  funext i j
  rw [load,store,(SecondExchange.read_code_fp (idx (i,j))).choose_spec.2,Equiv.symm_apply_apply]

private theorem size {m : ℕ} (v : SecondExchange.Pool m) (b : ℕ)
    (h : ∀ i, (v i).length ≤ b) : (SecondExchange.code m v).length ≤ 2*m*(b+1) := by
  induction m with
  | zero => simp [SecondExchange.code]
  | succ m ih =>
    rw [SecondExchange.code,pair_length,Nat.mul_succ 2 m,Nat.add_mul]
    have s := ih (fun i => v i.succ) (fun i => h i.succ)
    have a := h 0
    omega

def bound (p q : Polynomial ℕ) :=
  C 2 * p + C 2 + C 128 * (q.comp (C 2 * X + C 2 + p) + 1)

theorem store_length {p q : Polynomial ℕ} {x a : W} {c : Guesses}
    (ha : a.length ≤ p.eval x.length)
    (hc : ∀ i j, (c i j).length ≤ q.eval (pair x a).length) :
    (pair a (store c)).length ≤ (bound p q).eval x.length := by
  have len := size (m:=Width) (fun t => c (idx.symm t).1 (idx.symm t).2)
    (q.eval (pair x a).length) (fun _ => hc _ _)
  change (store c).length ≤ 128*(q.eval (pair x a).length+1) at len
  have mono := polynomial_eval_mono_nat q (show (pair x a).length ≤
    2*x.length+2+p.eval x.length by rw [pair_length];omega)
  change q.eval (pair x a).length ≤ q.eval (2*x.length+2+p.eval x.length) at mono
  simp only [bound,eval_add,eval_mul,eval_C,eval_one,eval_comp,eval_X]
  rw [pair_length]
  omega

def matrix (f : Filling) (p q : Polynomial ℕ) (V : Rules) (x z v : W) : Prop :=
  let a := pairFst z
  let u := pair x a
  let c := load (pairSnd z)
  a.length ≤ p.eval x.length ∧ total f (guess q V u c) = 1 ∧ complete q V u c v

def check (f : Filling) (p q : Polynomial ℕ) (V : Rules) : Language :=
  {t | matrix f p q V (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t)}

theorem check_pair (f : Filling) (p q : Polynomial ℕ) (V : Rules) (x z v : W) :
    pair (pair x z) v ∈ check f p q V ↔ matrix f p q V x z v := by
  simp only [check,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem shape (f : Filling) (p q : Polynomial ℕ) (V : Rules) :
    lang f p q V = polyExistsLang (bound p q) (polyForallLang q (check f p q V)) := by
  ext x
  constructor
  · rintro ⟨a,le,one⟩
    obtain ⟨c,hc,correct⟩ := list_exists q V (pair x a)
    refine ⟨pair a (store c), store_length le hc,fun v _ => (check_pair _ _ _ _ _ _ _).mpr ?_⟩
    simp only [matrix,pairFst_pair,pairSnd_pair,back,correct]
    refine ⟨le,one,fun i j hv => ?_⟩
    rw [correct]
    exact decide_eq_true ⟨v,hv⟩
  · rintro ⟨z,_,all⟩
    have parts (v : W) (l : v.length ≤ q.eval (pair x z).length) :=
      (check_pair _ _ _ _ _ _ _).mp (all v l)
    have zero := parts [] (Nat.zero_le _)
    have le : (pair x (pairFst z)).length ≤ (pair x z).length := by
      simp only [pair_length]
      exact Nat.add_le_add_left (pairFst_length_le z) _
    have eq := (enough q V (pair x (pairFst z)) (load (pairSnd z)) _
      (polynomial_eval_mono_nat q le)).mp (fun v l => (parts v l).2.2)
    refine ⟨pairFst z,zero.1,?_⟩
    rw [← eq]
    exact zero.2.1

private theorem all_fp {T : Type} [Fintype T] {p : W → T → Prop}
    (h : ∀ i, FPPred (fun z => p z i)) : FPPred (fun z => ∀ i, p z i) := by
  suffices ∀ s : Finset T, FPPred (fun z => ∀ i ∈ s, p z i) from
    (this Finset.univ).of_iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (FPPred.const True).of_iff fun _ => by simp
  | @insert i s _ ih => exact ((h i).and ih).of_iff fun _ => by simp

private theorem no_fp {A B : W → Prop} (a : FPPred A) (b : FPPred B) :
    FPPred (fun t => A t → B t) :=
  (a.not.or b).of_iff fun _ => by simp only [or_iff_not_imp_left,not_not]

private theorem flag_fp {A : W → Bool} (h : FPPred (fun t => A t = true)) (b : Bool) :
    FPPred (fun t => A t = b) := by
  cases b
  · exact h.not.of_iff fun t => by cases A t <;> decide
  · exact h

/-- Finite postprocessing of the already computed flags. No runtime
call to an existential truth oracle is permitted. -/
theorem finite_test (g : W → Block) (h : ∀ i j, FPPred (fun t => g t i j = true))
    (P : Block → Prop) : FPPred (fun t => P (g t)) := by
  have exactAt (G : Block) : FPPred (fun t => g t = G) := by
    have a : FPPred (fun t => ∀ i j, g t i j = G i j) :=
      all_fp fun i => all_fp fun j => flag_fp (h i j) (G i j)
    exact a.of_iff fun _ => by simp only [funext_iff]
  have all : FPPred (fun t => ∀ G : Block, g t = G → P G) :=
    all_fp fun G => no_fp (exactAt G) (FPPred.const (P G))
  exact all.of_iff fun _ => ⟨fun a => a _ rfl,fun a _ eq => eq ▸ a⟩

private theorem bound_fp (p : Polynomial ℕ) {x y : W → W} (hx : x ∈ FP) (hy : y ∈ FP) :
    FPPred (fun z => (y z).length ≤ p.eval (x z).length) :=
  (FPPred.le (UnaryFn.length hy) (UnaryFn.length (polyRulerFn_mem_FP p hx))).of_iff
    fun _ => by rw [polyRuler_length]

theorem public_check (f : Filling) (p q : Polynomial ℕ) {V : Rules} (h : publicRules V) :
    check f p q V ∈ Complexity.P := by
  let x := fun t => pairFst (pairFst t)
  let z := fun t => pairSnd (pairFst t)
  let u := fun t => pair (x t) (pairFst (z t))
  let c := fun t => load (pairSnd (z t))
  have hx : x ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hz : z ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have ha := mem_FP_comp hz pairFst_mem_FP
  have hu : u ∈ FP := mem_FP_pair hx ha
  have any (i j : Corner) {w : W → W} (hw : w ∈ FP) :
      FPPred (fun t => bit q V (u t) i j (w t)) :=
    (bound_fp q hu hw).and
      ((show FPPred (fun t => t ∈ V i j) from exists_decisionFn_of_mem_P (h i j)).comp
        (mem_FP_pair hu hw))
  have read (i j : Corner) : FPPred (fun t => guess q V (u t) (c t) i j = true) :=
    (any i j (mem_FP_comp (mem_FP_comp hz pairSnd_mem_FP) (load_fp i j))).of_iff
      fun t => decide_eq_true_iff.symm
  have passes := finite_test (fun t => guess q V (u t) (c t)) read (fun G => total f G = 1)
  have exhaustive : FPPred (fun t => complete q V (u t) (c t) (pairSnd t)) := by
    unfold complete
    exact all_fp fun i => all_fp fun j => no_fp (any _ _ pairSnd_mem_FP) (read i j)
  exact FPPred.mem_P ((bound_fp p hx ha).and (passes.and exhaustive))

theorem upper (f : Filling) (p q : Polynomial ℕ) {V : Rules} (h : publicRules V) :
    lang f p q V ∈ SigmaP 2 := by
  rw [shape]
  exact sigma_two _ _ (public_check f p q h)

/-- All second-level languages arise, and allowing arbitrary cell rules
instead of just the special one-extra-cell template adds no power. -/
theorem characterization {f : Filling} (hf : Weave.OddCube.Odd f) (L : Language) :
    L ∈ SigmaP 2 ↔ ∃ p q V, publicRules V ∧ L = lang f p q V := by
  constructor
  · intro h
    obtain ⟨p,q,R,hr,eq⟩ := (KernelNormal.normal_form hf L).mp h
    exact ⟨p,q,KernelNormal.gate R,KernelNormal.gate_P hr,eq⟩
  · rintro ⟨p,q,V,h,rfl⟩
    exact upper _ _ _ h

theorem returned (equal : Complexity.P = NP) (f : Filling) (p q : Polynomial ℕ)
    {V : Rules} (h : publicRules V) :
    ∃ F ∈ FP, ∀ x ∈ lang f p q V,
      (F x).length ≤ p.eval x.length ∧ total f (cells q V (pair x (F x))) = 1 := by
  let G : Language := {u | total f (cells q V u) = 1}
  have known (i j : Corner) : FPPred (fun t => cells q V t i j = true) := by
    have yes : polyExistsLang q (V i j) ∈ Complexity.P := equal.symm ▸ exists_bound q (h i j)
    have test : FPPred (fun t => t ∈ polyExistsLang q (V i j)) := exists_decisionFn_of_mem_P yes
    exact test.of_iff fun _ => decide_eq_true_iff.symm
  have ok : G ∈ Complexity.P := FPPred.mem_P (finite_test (cells q V) known (fun t => total f t = 1))
  exact ReturnSearch.selector equal p ok

end
end BarrierRoundTrip.UniformStack

#print axioms BarrierRoundTrip.UniformStack.shape
#print axioms BarrierRoundTrip.UniformStack.public_check
#print axioms BarrierRoundTrip.UniformStack.characterization
#print axioms BarrierRoundTrip.UniformStack.returned
