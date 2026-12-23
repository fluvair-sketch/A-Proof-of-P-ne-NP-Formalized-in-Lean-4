import StackExtension
import Mathlib.Tactic.Ring

/-! A set-containment problem inside the existential Cauchy stack.
On the pair (X,Y) only two diagonal entries vary at each outer address.
The table is accepted iff some address belongs to X but not to Y.
The multilinear extension depends at any point on the same scalar
linear functional applied to X and to Y. -/
namespace BarrierRoundTrip.StackPairs
open Weave.OddCube (Filling Corner origin)
open ProjectedDensity (Witness project)
open HiddenPanel (address Coords)
open ExtensionBound (vertex indicator indicator_degree indicator_value)
open Stack (Tables Axes accepts)
open MvPolynomial Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

abbrev Vec (m : ℕ) := Witness m → Bool
variable {m n : ℕ}
def special : Corner := (false,false,true)
def zero (n : ℕ) : Witness n := fun _ => false
def active (j : Corner) (x y : Bool) : Bool :=
  if j = origin then x else if j = special then !y else true

def pair (n : ℕ) (x y : Vec m) : Tables m n :=
  fun a i j w => decide (i = j ∧ w = zero n ∧ active j (x a) (y a) = true)

theorem column (n : ℕ) (x y : Vec m) (a : Witness m) (j : Corner) :
    Weave.OddCube.Odd (fun i => project (pair n x y a) i j) ↔ active j (x a) (y a) = true := by
  have col : (fun i => project (pair n x y a) i j) = fun i =>
      decide (i = j ∧ active j (x a) (y a) = true) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [project,pair,decide_eq_true_eq]
    exact ⟨fun ⟨_,p,_,r⟩ => ⟨p,r⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩
  rw [col]
  generalize active j (x a) (y a) = b
  rcases j with ⟨i,j,k⟩
  unfold Weave.OddCube.Odd
  cases b <;> cases i <;> cases j <;> cases k <;> decide

def differs (x y : Vec m) := ∃ a, x a = true ∧ y a = false

theorem criterion {f : Filling} (hf : Weave.OddCube.Odd f) (n : ℕ) (x y : Vec m) :
    accepts f (pair n x y) ↔ differs x y := by
  unfold accepts differs
  apply exists_congr
  intro a
  rw [LocalNatural.accept_iff hf]
  simp_rw [column]
  generalize x a = u
  generalize y a = v
  cases u <;> cases v <;> decide

theorem distinguish (x y : Vec m) (ne : x ≠ y) : differs x y ∨ differs y x := by
  obtain ⟨a,neq⟩ := Function.ne_iff.mp ne
  cases h : x a <;> cases k : y a
  · exact (neq (h.trans k.symm)).elim
  · exact Or.inr ⟨a,k,h⟩
  · exact Or.inl ⟨a,h,k⟩
  · exact (neq (h.trans k.symm)).elim

theorem identical (x : Vec m) : ¬ differs x x := by
  rintro ⟨a,h,e⟩
  exact Bool.false_ne_true (e.symm.trans h)

variable {K : Type} [Field K]

def interpolant (x : Vec m) : MvPolynomial (Fin m) K :=
  ∑ a, if x a then indicator a else 0

theorem interpolant_value (x : Vec m) (a : Witness m) :
    eval (vertex a) (interpolant x : MvPolynomial (Fin m) K) = if x a then 1 else 0 := by
  rw [interpolant,map_sum,sum_eq_single a]
  · split <;> simp [indicator_value]
  · intro b _ ne
    split <;> simp [indicator_value,Ne.symm ne]
  · simp

private theorem interpolant_low (x : Vec m) (i : Fin m) :
    degreeOf i (interpolant x : MvPolynomial (Fin m) K) ≤ 1 := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro a _
  split
  · exact indicator_degree _ _
  · simp

def pick {R : Type} [Ring R] (j : Corner) (u v : R) : R :=
  if j = origin then u else if j = special then 1-v else 1

private theorem pick_low (x y : Vec m) (j : Corner) (k : Fin m) :
    degreeOf k (pick j (interpolant x) (interpolant y) : MvPolynomial (Fin m) K) ≤ 1 := by
  unfold pick
  split
  · exact interpolant_low _ _
  split
  · rw [sub_eq_add_neg,show -(interpolant y : MvPolynomial (Fin m) K) =
        C (-1 : K) * interpolant y by simp]
    exact (degreeOf_add_le _ _ _).trans (max_le (by simp)
      ((degreeOf_C_mul_le _ _ _).trans (interpolant_low _ _)))
  · simp

def extension (n : ℕ) (x y : Vec m) : MvPolynomial (Axes m n) K :=
  ∑ j : Corner, MvPolynomial.rename Sum.inl (pick j (interpolant x) (interpolant y)) *
    MvPolynomial.rename Sum.inr (indicator (address j j (zero n)))

private theorem other {σ τ : Type} {r : σ → τ} (p : MvPolynomial σ K)
    (inj : Function.Injective r) (i : τ) (ne : ∀ j, r j ≠ i) :
    degreeOf i (MvPolynomial.rename r p) = 0 := by
  rw [degreeOf_def,degrees_rename_of_injective inj]
  apply Multiset.count_eq_zero_of_notMem
  intro mem
  obtain ⟨j,_,eq⟩ := Multiset.mem_map.mp mem
  exact ne j eq

theorem low (n : ℕ) (x y : Vec m) (j : Axes m n) :
    degreeOf j (extension n x y : MvPolynomial (Axes m n) K) ≤ 1 := by
  have l : Function.Injective (Sum.inl : Fin m → Axes m n) := fun _ _ e => Sum.inl.inj e
  have r : Function.Injective (Sum.inr : Coords n → Axes m n) := fun _ _ e => Sum.inr.inj e
  apply (degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun b _ => ?_
  apply (degreeOf_mul_le _ _ _).trans
  cases j with
  | inl i =>
    rw [degreeOf_rename_of_injective l,other _ r _ (by simp),Nat.add_zero]
    exact pick_low _ _ _ _
  | inr i =>
    rw [other _ l _ (by simp),degreeOf_rename_of_injective r,Nat.zero_add]
    exact indicator_degree _ _

def scalar (z : Axes m n → K) (x : Vec m) := eval (z ∘ Sum.inl) (interpolant x)
def answer (z : Axes m n → K) (u v : K) :=
  ∑ j : Corner, pick j u v * eval (z ∘ Sum.inr) (indicator (address j j (zero n)))

theorem evaluation (z : Axes m n → K) (x y : Vec m) :
    eval z (extension n x y) = answer z (scalar z x) (scalar z y) := by
  rw [extension,map_sum,answer]
  apply sum_congr rfl
  intro j _
  rw [map_mul,eval_rename,eval_rename]
  unfold pick scalar
  split
  · rfl
  split <;> simp

private theorem address_eq (i j t : Corner) (w : Witness n) :
    address i j w = address t t (zero n) ↔ i=t ∧ j=t ∧ w=zero n := by
  constructor
  · intro eq
    have e : HiddenPanel.header i j = HiddenPanel.header t t :=
      funext fun r => congrFun eq (Sum.inl r)
    have c := (HiddenPanel.header_eq _ _ _ _).mp e
    exact ⟨c.1,c.2,funext fun r => congrFun eq (Sum.inr r)⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

theorem represents (x y : Vec m) (a : Witness m) (i j : Corner) (w : Witness n) :
    eval (vertex (Stack.addr (a,j,i,w))) (extension n x y : MvPolynomial (Axes m n) K) =
      if pair n x y a i j w then 1 else 0 := by
  rw [evaluation,answer,sum_eq_single j]
  · change pick j (eval (vertex a) (interpolant x)) (eval (vertex a) (interpolant y)) *
      eval (vertex (address i j w)) (indicator (address j j (zero n))) = _
    rw [interpolant_value,interpolant_value,indicator_value]
    simp only [address_eq]
    by_cases eq : i=j
    · by_cases same : w=zero n
      · by_cases z : j = origin
        · simp [eq,same,pair,pick,active,z]
        · simp only [eq,same,pair,pick,active,ite_eq_right z,decide_eq_true_eq,true_and,mul_one,ite_true]
          by_cases z' : j = special <;> cases ey : y a <;> simp [z']
      · simp [same,pair]
    · simp [eq,pair]
  · intro t _ ne
    change _ * eval (vertex (address i j w)) (indicator (address t t (zero n))) = _
    simp [indicator_value,address_eq,Ne.symm ne]
  · simp

end
end BarrierRoundTrip.StackPairs

#print axioms BarrierRoundTrip.StackPairs.criterion
#print axioms BarrierRoundTrip.StackPairs.evaluation
#print axioms BarrierRoundTrip.StackPairs.represents
#print axioms BarrierRoundTrip.StackPairs.low
