import PairedQueries

/-! The midpoint with both side bits averaged is blind. Set both side
bits to 1 first, then a single multilinear query reads the missing side. -/
namespace BarrierRoundTrip.Paired
open ExtensionBound (Tree vertex multilinear_agree)
open ProjectedDensity (Witness)
open MvPolynomial
open scoped Classical
noncomputable section
variable {n : ℕ} {F : Type} [Field F]

private theorem side_low (c : Bool) (P : MvPolynomial (Matching.Axis n) F)
    (h : ∀ i, degreeOf i P ≤ 1) (j : Axis n) :
    degreeOf j (includeSide c P) ≤ 1 := by
  have inj : Function.Injective (embed (n:=n)) := by
    intro a b e;exact Option.some.inj (Option.some.inj e)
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

def canonical (b : Bool) (z : Witness n) : MvPolynomial (Axis n) F :=
  includeSide false (Matching.canonical (b == false) z) +
    includeSide true (Matching.canonical (b == true) z)

theorem low (b : Bool) (z : Witness n) (j : Axis n) :
    degreeOf j (canonical b z : MvPolynomial (Axis n) F) ≤ 1 :=
  (degreeOf_add_le _ _ _).trans (max_le
    (side_low _ _ (Matching.low _ _) j) (side_low _ _ (Matching.low _ _) j))

theorem canonical_ok (b : Bool) (z : Witness n) : valid b z (canonical b z : MvPolynomial (Axis n) F) := by
  refine ⟨fun i => (low _ _ _).trans (by decide),?_⟩
  rintro ⟨c,a⟩ ⟨d,u,v⟩
  have rest : (vertex (point (c,a) (d,u,v)) ∘ embed : Matching.Axis n → F) =
      vertex (Matching.atBit a u v) := rfl
  rw [canonical,map_add,eval_include,eval_include,rest,
    (Matching.canonical_ok _ _).2,(Matching.canonical_ok _ _).2]
  cases c <;> cases d <;> simp [vertex,point,edge]

def choice (n : ℕ) (s : F) : Axis n → F
  | none => s
  | some none => s
  | some (some _) => 1/2

theorem weigh (two : (2:F) ≠ 0) (s : F) (b : Bool) (z : Witness n)
    (P : MvPolynomial (Axis n) F) (ml : ∀ j, degreeOf j P ≤ 1) (ok : valid b z P) :
    (2:F)^(3*n) * eval (choice n s) P =
      (1-s)*(1-s)*((Matching.selected (b == false) z).card : F) +
      s*s*((Matching.selected (b == true) z).card : F) := by
  have agree (x : Axis n → Bool) :
      eval (vertex x) P = eval (vertex x) (canonical b z) := by
    obtain ⟨l,r,rfl⟩ := all x
    rw [ok.2,(canonical_ok b z).2]
  rw [multilinear_agree P _ ml (low b z) agree,canonical,map_add,eval_include,eval_include]
  have rest : choice n s ∘ embed = (fun _ : Matching.Axis n => (1:F)/2) := rfl
  have one (t : Bool) := Matching.midpoint two t z _
    (Matching.low t z) (Matching.canonical_ok t z)
  rw [rest,mul_add]
  simp only [choice,Bool.false_eq_true,ite_false,ite_true]
  rw [mul_left_comm ((2:F)^(3*n)) ((1-s)*(1-s)),
    mul_left_comm ((2:F)^(3*n)) (s*s),one,one]

theorem blind (two : (2:F) ≠ 0) (b : Bool) (z : Witness n)
    (P : MvPolynomial (Axis n) F) (ml : ∀ j, degreeOf j P ≤ 1) (ok : valid b z P) :
    (2:F)^(3*n) * eval (choice n (1/2:F)) P =
      (1/2:F)*(1/2:F)*(((2^n-1 : ℕ):F)+(2:F)^n) := by
  have half : (1:F)-1/2 = 1/2 := by
    apply (sub_eq_iff_eq_add).mpr
    rw [← add_div,one_add_one_eq_two,div_self two]
  rw [weigh two _ _ _ P ml ok,half,Matching.card,Matching.card,← mul_add]
  cases b <;> simp [add_comm]

theorem on_one (two : (2:F) ≠ 0) (b : Bool) (z : Witness n)
    (P : MvPolynomial (Axis n) F) (ml : ∀ j, degreeOf j P ≤ 1) (ok : valid b z P) :
    (2:F)^(3*n) * eval (choice n (1:F)) P ≠ (2:F)^n ↔ b=true := by
  rw [weigh two _ _ _ P ml ok,Matching.card,Matching.card]
  have le : 1 ≤ (2:ℕ)^n := Nat.pow_pos (by decide)
  cases b <;> simp [Nat.cast_sub le]

def tester (n : ℕ) (F : Type) [Field F] : Tree (ReadPanel.Single F) (Axis n) :=
  .ask () (choice n (1:F)) (fun v => .leaf (decide ((2:F)^(3*n)*v ≠ (2:F)^n)))

def works (R : Tree (ReadPanel.Single F) (Axis n)) :=
  ∀ b z (P : MvPolynomial (Axis n) F), (∀ j, degreeOf j P ≤ 1) → valid b z P →
    R.run (fun _ => P) = b

theorem exact_one [Fintype F] (two : (2:F) ≠ 0) (n : ℕ) :
    works (tester n F) ∧ (tester n F).depth = 1 ∧
    ∀ R : Tree (ReadPanel.Single F) (Axis n), works R → 1 ≤ R.depth := by
  refine ⟨?_,?_,fun R ok => ?_⟩
  · intro b z P ml ok
    apply Bool.eq_iff_iff.mpr
    change decide ((2:F)^(3*n) * eval (choice n (1:F)) P ≠ (2:F)^n) = true ↔ _
    rw [decide_eq_true_eq,on_one two b z P ml ok]
  · rw [tester,Tree.depth];simp [Tree.depth]
  · cases R with
    | leaf c =>
      let z : Witness n := fun _ => false
      have both (b : Bool) : c=b := ok b z _ (low b z) (canonical_ok b z)
      exact (Bool.false_ne_true ((both false).symm.trans (both true))).elim
    | ask => exact Nat.succ_pos _

end
end BarrierRoundTrip.Paired
#print axioms BarrierRoundTrip.Paired.blind
#print axioms BarrierRoundTrip.Paired.on_one
#print axioms BarrierRoundTrip.Paired.exact_one
