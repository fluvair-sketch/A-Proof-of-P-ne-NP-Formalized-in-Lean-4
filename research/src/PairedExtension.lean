import PairedMatching

/-! One polynomial on both branches, including the left and right side
bits. Two selectors interpolate the disjoint union. Both components
share precisely the same multiquadratic spike on the last n coordinates. -/
namespace BarrierRoundTrip.Paired
open Joint MvPolynomial
open ProjectedDensity (Witness)
open ExtensionBound (vertex)
open scoped Classical
noncomputable section

abbrev Axis (n : ℕ) := Option (Option (Matching.Axis n))
variable {n : ℕ} {F : Type} [Field F]
def embed (j : Matching.Axis n) : Axis n := some (some j)
def point (l : Left n) (r : Right n) : Axis n → Bool
  | none => l.1
  | some none => r.1
  | some (some j) => Matching.atBit l.2 r.2.1 r.2.2 j

theorem all (v : Axis n → Bool) : ∃ l r, v = point (n:=n) l r := by
  obtain ⟨a,u,w,h⟩ := Matching.all_bits (v ∘ embed)
  refine ⟨(v none,a),(v (some none),u,w),?_⟩
  funext j
  rcases j with _|(_|j)
  · rfl
  · rfl
  · exact congrFun h j

def chooseSide (b : Bool) (i : Axis n) : MvPolynomial (Axis n) F :=
  if b then X i else 1 + C (-1) * X i

theorem choose_at (b : Bool) (i : Axis n) (x : Axis n → F) :
    eval x (chooseSide b i) = if b then x i else 1 - x i := by
  cases b <;> simp [chooseSide,sub_eq_add_neg]

theorem choose_degree (b : Bool) (i j : Axis n) :
    degreeOf j (chooseSide b i : MvPolynomial (Axis n) F) ≤ if j=i then 1 else 0 := by
  rw [← degreeOf_X (R:=F)]
  unfold chooseSide
  split
  · exact le_rfl
  · exact (degreeOf_add_le _ _ _).trans (max_le (by simp) (degreeOf_C_mul_le _ _ _))

def includeSide (c : Bool) (P : MvPolynomial (Matching.Axis n) F) : MvPolynomial (Axis n) F :=
  chooseSide c none * chooseSide c (some none) * rename embed P

theorem eval_include (c : Bool) (P : MvPolynomial (Matching.Axis n) F) (x : Axis n → F) :
    eval x (includeSide c P) =
      (if c then x none else 1-x none) * (if c then x (some none) else 1-x (some none)) *
        eval (x ∘ embed) P := by
  rw [includeSide,map_mul,map_mul,choose_at,choose_at,eval_rename]

theorem degree_include (c : Bool) (P : MvPolynomial (Matching.Axis n) F)
    (h : ∀ i, degreeOf i P ≤ 2) (j : Axis n) :
    degreeOf j (includeSide c P) ≤ 2 := by
  have inj : Function.Injective (embed (n:=n)) := by
    intro a b e
    exact Option.some.inj (Option.some.inj e)
  have off (t : Axis n) (miss : ∀ i, embed i ≠ t) : degreeOf t (rename embed P) = 0 := by
    rw [degreeOf_def,degrees_rename_of_injective inj]
    apply Multiset.count_eq_zero_of_notMem
    intro mem
    obtain ⟨i,_,e⟩ := Multiset.mem_map.mp mem
    exact miss i e
  unfold includeSide
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add_right ((degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add (choose_degree _ _ _) (choose_degree _ _ _))) _).trans
  rcases j with _|(_|j)
  · rw [off _ (by simp [embed])];simp
  · rw [off _ (by simp [embed])];simp
  · change _ + degreeOf (embed j) (rename embed P) ≤ _
    rw [degreeOf_rename_of_injective inj]
    simpa using h j

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

def ext (A : Data K) (n : ℕ) (i : ι) : MvPolynomial (Axis n) (K i) :=
  includeSide false (Matching.ext (page false A) n i) +
    includeSide true (Matching.ext (page true A) n i)

theorem degree (A : Data K) (n : ℕ) (i : ι) (j : Axis n) :
    degreeOf j (ext A n i) ≤ 2 := by
  exact (degreeOf_add_le _ _ _).trans (max_le
    (degree_include _ _ (Matching.bounded _ _ _) j) (degree_include _ _ (Matching.bounded _ _ _) j))

theorem agrees (A : Data K) (i : ι) (l : Left n) (r : Right n) :
    eval (vertex (point l r)) (ext A n i) =
      if edge (A n).bit (A n).key l r then 1 else 0 := by
  obtain ⟨c,a⟩ := l
  obtain ⟨d,u,v⟩ := r
  have tail : (vertex (point (c,a) (d,u,v)) ∘ embed : Matching.Axis n → K i) =
      vertex (Matching.atBit a u v) := rfl
  rw [ext,map_add,eval_include,eval_include,tail,Matching.agrees,Matching.agrees]
  cases c <;> cases d <;> simp [vertex,point,edge,page]

def weight {n : ℕ} (x : Axis n → F) (b : Bool) (z : Witness n) :=
  let u := (x ∘ embed) ∘ Sum.inl
  (1-x none)*(1-x (some none))*eval u (Matching.mask (b == false) z) +
    x none*x (some none)*eval u (Matching.mask (b == true) z)

theorem evaluation (A : Data K) (n : ℕ) (i : ι) (x : Axis n → K i) :
    eval x (ext A n i) =
      weight x (A n).bit (A n).key * eval ((x ∘ embed) ∘ Sum.inr) ((A n).spike i) := by
  rw [ext,map_add,eval_include,eval_include,Matching.eval_ext,Matching.eval_ext]
  simp only [Bool.false_eq_true,ite_false,ite_true,weight,page,add_mul,mul_assoc]

def query (n : ℕ) (i : ι) (x : Axis n → K i) (out : K i → Bool) : Request K :=
  .probe n i ((x ∘ embed) ∘ Sum.inr) (weight x) out

theorem response (A : Data K) (n : ℕ) (i : ι) (x : Axis n → K i) (out : K i → Bool) :
    answer A (query n i x out) = out (eval x (ext A n i)) := by
  rw [evaluation];rfl

end
end BarrierRoundTrip.Paired
#print axioms BarrierRoundTrip.Paired.degree
#print axioms BarrierRoundTrip.Paired.agrees
#print axioms BarrierRoundTrip.Paired.response
