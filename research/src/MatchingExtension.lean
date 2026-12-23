import OpenMatching

/-! An actual multiquadratic extension of the cut graph itself, in
three disjoint n-bit blocks (a,u,v). The first two blocks encode
the allowed partial identity. The last block carries the very same
hidden spike as the raw eight-point K15 panel. -/
namespace BarrierRoundTrip.Matching
open Joint
open ExtensionBound (vertex indicator indicator_value indicator_degree)
open ProjectedDensity (Witness)
open MvPolynomial Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev LeftAxis (n : ℕ) := Fin n ⊕ Fin n
abbrev Axis (n : ℕ) := LeftAxis n ⊕ Fin n
def pairAt (a u : Witness n) : LeftAxis n → Bool := Sum.elim a u
def atBit (a u v : Witness n) : Axis n → Bool := Sum.elim (pairAt a u) v

theorem pair_eq (a u z : Witness n) : pairAt a u = pairAt z z ↔ a=z ∧ u=z := by
  constructor
  · intro e
    exact ⟨funext fun j => congrFun e (.inl j),funext fun j => congrFun e (.inr j)⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem all_bits (x : Axis n → Bool) : ∃ a u v : Witness n, x = atBit a u v := by
  refine ⟨fun j => x (.inl (.inl j)),fun j => x (.inl (.inr j)),fun j => x (.inr j),?_⟩
  funext j
  rcases j with (t|t)|t <;> rfl

section Weight
variable {F : Type} [Field F]

def mask (b : Bool) (z : Witness n) : MvPolynomial (LeftAxis n) F :=
  ∑ t ∈ Finset.univ.filter (active b z), indicator (pairAt t t)

theorem mask_degree (b : Bool) (z : Witness n) (j : LeftAxis n) :
    degreeOf j (mask b z : MvPolynomial (LeftAxis n) F) ≤ 1 := by
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun _ _ => indicator_degree _ _

theorem mask_value (b : Bool) (z a u : Witness n) :
    eval (vertex (pairAt a u)) (mask b z : MvPolynomial (LeftAxis n) F) =
      if u=a ∧ active b z a then 1 else 0 := by
  rw [mask,map_sum]
  split
  · rename_i h
    obtain ⟨eq,allowed⟩ := h
    subst u
    rw [sum_eq_single a]
    · simp [indicator_value]
    · intro t _ ne
      simp [indicator_value,pair_eq,Ne.symm ne]
    · exact fun miss => (miss (Finset.mem_filter.mpr ⟨mem_univ _,allowed⟩)).elim
  · rename_i no
    apply sum_eq_zero
    intro t ht
    have h : pairAt a u ≠ pairAt t t := by
      intro e
      obtain ⟨rfl,rfl⟩ := (pair_eq _ _ _).mp e
      exact no ⟨rfl,(Finset.mem_filter.mp ht).2⟩
    rw [indicator_value,ite_eq_right h]

private theorem outside {σ τ : Type} {g : σ → τ} (p : MvPolynomial σ F)
    (inj : Function.Injective g) (j : τ) (miss : ∀ i, g i ≠ j) :
    degreeOf j (rename g p) = 0 := by
  rw [degreeOf_def,degrees_rename_of_injective inj]
  apply Multiset.count_eq_zero_of_notMem
  intro h
  obtain ⟨i,_,e⟩ := Multiset.mem_map.mp h
  exact miss i e

end Weight

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

def ext (A : Data K) (n : ℕ) (i : ι) : MvPolynomial (Axis n) (K i) :=
  rename Sum.inl (mask (A n).bit (A n).key) * rename Sum.inr ((A n).spike i)

theorem bounded (A : Data K) (n : ℕ) (i : ι) (j : Axis n) :
    degreeOf j (ext A n i) ≤ 2 := by
  have hl : Function.Injective (Sum.inl : LeftAxis n → Axis n) :=
    fun _ _ e => Sum.inl.inj e
  have hr : Function.Injective (Sum.inr : Fin n → Axis n) :=
    fun _ _ e => Sum.inr.inj e
  unfold ext
  apply (degreeOf_mul_le _ _ _).trans
  cases j with
  | inl l =>
    rw [degreeOf_rename_of_injective hl,outside _ hr _ (by simp),Nat.add_zero]
    exact (mask_degree _ _ _).trans (by decide)
  | inr r =>
    rw [degreeOf_rename_of_injective hr,outside _ hl _ (by simp),Nat.zero_add]
    exact ((A n).valid i).1 r

theorem eval_ext (A : Data K) (n : ℕ) (i : ι) (x : Axis n → K i) :
    eval x (ext A n i) = eval (x ∘ Sum.inl) (mask (A n).bit (A n).key) *
      eval (x ∘ Sum.inr) ((A n).spike i) := by
  rw [ext,map_mul,eval_rename,eval_rename]

theorem agrees (A : Data K) (i : ι) (a u v : Witness n) :
    eval (vertex (atBit a u v)) (ext A n i) =
      if edge (A n).bit (A n).key a (u,v) then 1 else 0 := by
  rw [eval_ext]
  change eval (vertex (pairAt a u)) (mask (A n).bit (A n).key) *
    eval (vertex v) ((A n).spike i) = _
  rw [mask_value,((A n).valid i).2]
  by_cases h : v=(A n).key
  · simp [h,edge]
  · simp [edge,h]

def query (n : ℕ) (i : ι) (x : Axis n → K i) (out : K i → Bool) : Request K :=
  .probe n i (x ∘ Sum.inr) (fun b z => eval (x ∘ Sum.inl) (mask b z)) out

theorem one_query (A : Data K) (n : ℕ) (i : ι) (x : Axis n → K i) (out : K i → Bool) :
    answer A (query n i x out) = out (eval x (ext A n i)) := by
  rw [eval_ext]
  rfl

end
end BarrierRoundTrip.Matching
#print axioms BarrierRoundTrip.Matching.bounded
#print axioms BarrierRoundTrip.Matching.agrees
#print axioms BarrierRoundTrip.Matching.one_query
