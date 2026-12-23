import FiberSites

/-! Cut the twisted boundary transversely. Join false to false and
true to true, once, in the SAME record. No sheet, counter, register,
or change of sign is present at the two straight connections. -/
namespace PlainSeal
open TwistSeal FiberBalance

def gap (n : ℕ) (x : Rails) : Rail := fun a => x n a ^^ x (-(n:ℤ)-1) a
def closed (n : ℕ) (x : Rails) := ∀ a, x n a = x (-(n:ℤ)-1) a
def feasible (n : ℕ) (d : Rails) (g : Rail) :=
  ∃ x r, Interior n x r d ∧ gap n x = g

theorem direct (n : ℕ) (x : Rails) : closed n x ↔ gap n x=empty := by
  rw [closed,funext_iff]
  exact forall_congr' fun _ =>
    (by decide : ∀ u v : Bool, u=v ↔ (u ^^ v)=false) _ _

theorem unchanged (n : ℕ) (x : Rails) : flux (gap n x) = flux (seam n x) :=
  (by decide : ∀ a b c d : Bool, ((a ^^ c) ^^ (b ^^ d)) = ((a ^^ d) ^^ (b ^^ c)))
    (x n false) (x n true) (x (-(n:ℤ)-1) false) (x (-(n:ℤ)-1) true)

theorem balance (n : ℕ) (x : Rails) (r : ℤ → Bool) :
    (flux (gap n x) ^^ bulk n (inside x r)) = true := by
  rw [unchanged,law_of_cut]

theorem displacement (n : ℕ) (d x : Rails) :
    gap n (change n d x) = cross (gap n x) (accumulated n d) := by
  funext a
  unfold gap change cross accumulated
  rw [left]
  exact (by decide : ∀ u v w : Bool,
    ((u ^^ w) ^^ (v ^^ false)) = ((u ^^ v) ^^ w)) _ _ _

theorem boundaries (n : ℕ) (m : Rail) : gap n (stepRail m)=m := by
  funext a
  simp [gap,stepRail,show -(n:ℤ)-1<0 by omega]

/-- Necessity and sufficiency on the ordinary ring, with the prescribed
interior errors counted in the original equations. -/
theorem prescribe (n : ℕ) (d : Rails) (g : Rail) :
    feasible n d g ↔ (flux g ^^ bulk n d)=true := by
  constructor
  · rintro ⟨x,r,h,e⟩
    rw [← e,unchanged]
    exact (FiberBalance.prescribe n d (seam n x)).mp ⟨x,r,h,rfl⟩
  · intro hit
    let m := cross g (accumulated n d)
    have odd : flux m=true := (flux_cross _ _).trans hit
    let r := fun j => charge j (m false)
    refine ⟨change n d (stepRail m),r,fun i lo hi a => ?_,?_⟩
    · rw [defect _ _ _ _ _ lo,(inside_zero _ _ _ _).mpr (step_law odd i a)]
      exact Bool.false_xor _
    · rw [displacement,boundaries]
      funext a
      exact (by decide : ∀ u v : Bool, ((u ^^ v) ^^ v)=u) (g a) (accumulated n d a)

theorem sealed_iff (n : ℕ) (d : Rails) :
    (∃ x r, Interior n x r d ∧ closed n x) ↔ bulk n d=true := by
  simp_rw [direct]
  exact (prescribe n d empty).trans (by rw [show flux empty=false from rfl,Bool.false_xor])

theorem one (X : Memory.Table) (n : ℕ) : flux (gap n X.rails)=true := by
  have jump := TwistSeal.jump (n:=n) (x:=X.rails) (r:=X.rungs)
    (fun i _ _ a => X.meets i a)
  exact (by decide : ∀ a b c d : Bool, (a ^^ b) ≠ (c ^^ d) →
    ((a ^^ c) ^^ (b ^^ d))=true) _ _ _ _ jump

theorem single (X : Memory.Table) (n : ℕ) : ∃! a, X.rails n a ≠ X.rails (-(n:ℤ)-1) a := by
  have e := one X n
  have f : ∀ p q : Rail, flux (cross p q)=true → ∃! a, p a ≠ q a := by
    intro p q h
    rcases (flux_eq_true_iff _).mp h with h|h
    · refine ⟨false,?_,?_⟩
      · exact (by decide : ∀ a b : Bool, (a ^^ b)=true → a ≠ b) _ _ h.1
      · intro a ne;cases a
        · rfl
        · exact (ne ((by decide : ∀ a b : Bool, (a ^^ b)=false → a=b) _ _ h.2)).elim
    · refine ⟨true,?_,?_⟩
      · exact (by decide : ∀ a b : Bool, (a ^^ b)=true → a ≠ b) _ _ h.2
      · intro a ne;cases a
        · exact (ne ((by decide : ∀ a b : Bool, (a ^^ b)=false → a=b) _ _ h.1)).elim
        · rfl
  exact f (X.rails n) (X.rails (-(n:ℤ)-1)) e

theorem impossible (n : ℕ) (x : Rails) (r : ℤ → Bool)
    (good : ∀ i : ℤ, -(n:ℤ) ≤ i → i ≤ n → ∀ a, law x r i a)
    (same : closed n x) : False :=
  TwistSeal.jump good (congrArg flux (funext same))

/-- On the GIVEN open history, keep every rung. Select one column for
the internal cut. The left segment is unchanged, the right segment has
only the mismatched lane corrected, and the two ends agree literally. -/
theorem resew (X : Memory.Table) (n : ℕ) (i : ℤ) (lo : -(n:ℤ) ≤ i) (hi : i ≤ n) :
    ∃ x : Rails, closed n x ∧
      Interior n x X.rungs (slot i (gap n X.rails)) ∧
      (∀ j : ℤ, -(n:ℤ)-1 ≤ j → j < i → x j=X.rails j) ∧
      (∀ j : ℤ, i ≤ j → j ≤ n → x j=cross (X.rails j) (gap n X.rails)) ∧
      (∃! a, ¬law x X.rungs i a) ∧
      ∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → j ≠ i → ∀ a, law x X.rungs j a := by
  let m := gap n X.rails
  let d := slot i m
  let x := change n d X.rails
  have actual : Interior n x X.rungs d := by
    intro j a b t
    unfold x
    rw [defect n d _ _ j a,(inside_zero _ _ _ _).mpr (X.meets _ _)]
    exact Bool.false_xor _
  refine ⟨x,(direct n x).mpr ?_,actual,?_,?_,?_,?_⟩
  · unfold x d
    rw [displacement,at_slot lo hi]
    funext a;exact Bool.xor_self _
  · intro j start before
    unfold x change prefixAt d
    rw [row_slot lo,ite_eq_right (by omega)]
    funext a;exact Bool.xor_false _
  · intro j after stop
    unfold x change prefixAt d
    rw [row_slot lo,ite_eq_left (by omega)]
  · have mismatch (a : Bool) : ¬law x X.rungs i a ↔ X.rails n a ≠ X.rails (-(n:ℤ)-1) a := by
      rw [← inside_zero,actual i lo hi a]
      simp only [d,slot,ite_true,m,gap]
      exact (by decide : ∀ a b : Bool, ¬(a ^^ b)=false ↔ a≠b) _ _
    simp_rw [mismatch]
    exact single X n
  · intro j start stop other a
    rw [← inside_zero,actual j start stop a]
    simp [d,slot,other,empty]

end PlainSeal
#print axioms PlainSeal.prescribe
#print axioms PlainSeal.sealed_iff
#print axioms PlainSeal.single
#print axioms PlainSeal.impossible
#print axioms PlainSeal.resew
