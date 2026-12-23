import PairedWorld

/-! Exact worst-case query complexity of the common side. A missing
vertex is guaranteed. Restricting to the right sheet gives the upper bound. The upper bound reads Boolean vertices only. -/
namespace BarrierRoundTrip.Paired
open Joint
open ExtensionBound (Tree Probe Spike vertex indicator indicator_degree indicator_value hidden_word)
open ProjectedDensity (Witness)
open MvPolynomial Finset
open scoped Classical
noncomputable section
variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] {n : ℕ}

def valid (b : Bool) (z : Witness n) {F : Type} [Field F] (P : MvPolynomial (Axis n) F) :=
  (∀ j, degreeOf j P ≤ 2) ∧
  ∀ l r, eval (vertex (point l r)) P = if edge b z l r then 1 else 0

def solves (R : Tree K (Axis n)) :=
  ∀ b z (P : ∀ i, MvPolynomial (Axis n) (K i)), (∀ i, valid b z (P i)) →
    (R.run P = true ↔ b = true)

omit [∀ i, Field (K i)] [∀ i, Fintype (K i)] in
def tail (x : Probe K (Axis n)) : Probe K (Fin n) := ⟨x.1,(x.2 ∘ embed) ∘ Sum.inr⟩

theorem indistinguishable (R : Tree K (Axis n)) (small : R.count < 2^n) :
    ∃ z : Witness n, ∀ b, ∃ P : ∀ i, MvPolynomial (Axis n) (K i),
      (∀ i, valid b z (P i)) ∧ R.run P = R.allZero := by
  have few := lt_of_le_of_lt (Finset.card_image_le (s:=R.record) (f:=tail))
    (lt_of_le_of_lt R.card_le_count small)
  obtain ⟨z,P,good,zero⟩ := hidden_word _ few
  refine ⟨z,fun b => ?_⟩
  let start : Data K := fun t => ⟨false,fun _ => false,fun _ => indicator (fun _ => false),
    fun _ => ⟨fun j => (indicator_degree _ j).trans (by decide),fun _ => indicator_value _ _⟩⟩
  let chosen : Slice K n := ⟨b,z,P,good⟩
  let A : Data K := Function.update start n chosen
  have atN : A n = chosen := Function.update_self _ _ _
  refine ⟨ext A n,fun i => ⟨degree A n i,?_⟩,R.match_zero _ ?_⟩
  · intro l r
    have ok := agrees A i l r
    rw [atN] at ok
    exact ok
  · intro x mem
    have silent : eval ((x.2 ∘ embed) ∘ Sum.inr) (P x.1) = 0 :=
      zero (tail x) (Finset.mem_image_of_mem _ mem)
    rw [evaluation,atN,show chosen.spike x.1 = P x.1 from rfl,silent,mul_zero]

theorem lower (R : Tree K (Axis n)) (ok : solves R) : 2^n ≤ R.depth := by
  apply le_trans _ R.count_le_depth
  by_contra! small
  obtain ⟨z,all⟩ := indistinguishable R small
  have reply (b : Bool) : R.allZero = true ↔ b=true := by
    obtain ⟨P,hp,run⟩ := all b
    rw [← run,ok _ _ _ hp]
  exact Bool.false_ne_true ((reply false).mp ((reply true).mpr rfl))

theorem actual (R : Tree K (Axis n)) (ok : solves R) :
    ∃ (b : Bool) (z : Witness n) (P : ∀ i, MvPolynomial (Axis n) (K i)),
      (∀ i, valid b z (P i)) ∧ 2^n ≤ Stack.spent R P := by
  by_contra! small
  let d := 2^n-1
  have correct : solves (Stack.stop R d) := by
    intro b z P hp
    have lt := small b z P hp
    rw [Stack.stop_run R _ d (by unfold d;omega)]
    exact ok _ _ _ hp
  have bad := (lower _ correct).trans (Stack.stop_depth R d)
  have pos : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  unfold d at bad;omega

/-- Only query the N edges from (true,a) to (true,a,a). When b=false one and only one
of them is an edge. When b=true none of them is. -/
private def scan (i : ι) : List (Witness n) → Tree K (Axis n)
  | [] => .leaf true
  | a::as => .ask i (vertex (point (true,a) (true,a,a))) (fun y => if y=1 then .leaf false else scan i as)

private theorem budget (i : ι) (xs : List (Witness n)) :
    (scan (K:=K) i xs).depth ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [scan,Tree.depth,List.length_cons]
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro y _
    split
    · exact Nat.zero_le _
    · exact ih

omit [∀ i, Fintype (K i)] in
private theorem scan_iff (i : ι) (xs : List (Witness n)) (b : Bool) (z : Witness n)
    (P : ∀ j, MvPolynomial (Axis n) (K j)) (h : valid b z (P i)) :
    (scan i xs).run P = true ↔ ∀ a ∈ xs, ¬edge b z (true,a) (true,a,a) := by
  induction xs with
  | nil => simp [scan,Tree.run]
  | cons a xs ih =>
    rw [scan,Tree.run,h.2]
    by_cases e : edge b z (true,a) (true,a,a)
    · simp [e,Tree.run]
    · simp [e,ih]

theorem optimum (i : ι) (n : ℕ) :
    ∃ R : Tree K (Axis n), solves R ∧ R.depth = 2^n := by
  let xs := (Finset.univ : Finset (Witness n)).toList
  let R := scan (K:=K) i xs
  have ok : solves R := by
    intro b z P h
    rw [show R = scan (K:=K) i xs by rfl,scan_iff i xs b z P (h i)]
    simp only [xs,Finset.mem_toList,Finset.mem_univ,true_implies]
    constructor
    · intro no
      cases b
      · exact (no z ((diagonal _ _ _).mpr ⟨rfl,rfl⟩)).elim
      · rfl
    · rintro rfl a h
      exact Bool.false_ne_true ((diagonal _ _ _).mp h).2.symm
  have len : xs.length = 2^n := by
    simp [xs,Witness]
  exact ⟨R,ok,le_antisymm ((budget i xs).trans_eq len) (lower R ok)⟩

end
end BarrierRoundTrip.Paired
#print axioms BarrierRoundTrip.Paired.lower
#print axioms BarrierRoundTrip.Paired.actual
#print axioms BarrierRoundTrip.Paired.optimum
