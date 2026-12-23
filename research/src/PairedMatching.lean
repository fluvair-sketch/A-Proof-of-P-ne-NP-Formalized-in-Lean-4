import SeamConclusion

/-! A matching version of the mixed promise. The two components use
the same key and complementary bits, with no edges joining them.
There is always exactly one isolated left point. Its side is the label. -/
namespace BarrierRoundTrip.Paired
open Joint
open ProjectedDensity (Witness)
open scoped Classical
noncomputable section

abbrev Left (n : ℕ) := Bool × Witness n
abbrev Right (n : ℕ) := Bool × Matching.Right n
variable {n : ℕ}

def edge (b : Bool) (z : Witness n) (l : Left n) (r : Right n) :=
  l.1 = r.1 ∧ Matching.edge (b == l.1) z l.2 r.2

def emptyAt (b : Bool) (z : Witness n) (l : Left n) := ¬∃ r, edge b z l r

theorem left {b : Bool} {z : Witness n} {l : Left n} {r s : Right n}
    (hr : edge b z l r) (hs : edge b z l s) : r=s :=
  Prod.ext (hr.1.symm.trans hs.1) (Matching.left hr.2 hs.2)

theorem right {b : Bool} {z : Witness n} {l p : Left n} {r : Right n}
    (hl : edge b z l r) (hp : edge b z p r) : l=p :=
  Prod.ext (hl.1.trans hp.1.symm) (hl.2.1.symm.trans hp.2.1)

theorem isolated (b : Bool) (z : Witness n) (l : Left n) :
    emptyAt b z l ↔ l = (b,z) := by
  have lab : emptyAt b z l ↔ Matching.isolated (b == l.1) z l.2 := by
    apply not_congr
    exact ⟨fun ⟨r,h⟩ => ⟨_,h.2⟩,fun ⟨r,h⟩ => ⟨(l.1,r),rfl,h⟩⟩
  rw [lab,Matching.unique]
  rcases l with ⟨s,u⟩
  change (u=z ∧ (b == s) = true) ↔ (s,u)=(b,z)
  rw [beq_iff_eq,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩

theorem promise (b : Bool) (z : Witness n) :
    (∃! l : Left n, emptyAt b z l) ∧
    (∃ l r, edge b z l r) ∧
    (∀ l, emptyAt b z l → l.1=b) ∧
    (∀ l, ¬emptyAt b z l → ∃! r, edge b z l r) := by
  refine ⟨⟨(b,z),(isolated _ _ _).mpr rfl,fun _ h => (isolated _ _ _).mp h⟩,
    ⟨(!b,z),(!b,z,z),rfl,rfl,rfl,Or.inr ?_⟩,?_,?_⟩
  · cases b <;> rfl
  · intro l h;rw [(isolated _ _ _).mp h]
  · intro l no
    obtain ⟨r,h⟩ := not_not.mp no
    exact ⟨r,h,fun t g => left g h⟩

/-- A fixed diagonal check in the true component. It is the unique
negative witness test for the original label. -/
theorem diagonal (b : Bool) (z a : Witness n) :
    edge b z (true,a) (true,a,a) ↔ a=z ∧ b=false := by
  cases b <;> simp [edge,Matching.edge,Matching.active]

theorem first_bit (b : Bool) (z : Witness n) :
    (∃ a, emptyAt b z (true,a)) ↔ b=true := by
  simp [isolated,eq_comm]

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

def page (c : Bool) (A : Data K) : Data K := fun m =>
  ⟨(A m).bit == c, (A m).key,(A m).spike,(A m).valid⟩

theorem same_page (A : Data K) (z : ProjectedDensity.Witness n) :
    (∃ r, edge (A n).bit (A n).key (true,z) r) ↔
      ∃ r, Matching.edge (A n).bit (A n).key z r := by
  have e : ((A n).bit == true) = (A n).bit := by cases (A n).bit <;> rfl
  simp only [edge,e]
  exact ⟨fun ⟨r,h⟩ => ⟨_,h.2⟩,fun ⟨r,h⟩ => ⟨(true,r),rfl,h⟩⟩

theorem kernel (i : ι) (A : Data K) (x : W) (m t : ℕ) (len : x.length=m+t) :
    (∃ a, emptyAt (A x.length).bit (A x.length).key (true,a)) ↔
      Stack.accepts K15Code.f (AccessGap.stackAt (Guarded.base i (panels A)) m t) :=
  (first_bit _ _).trans (AccessGap.exact i (Guarded.blank K) (panels A) x m t len)

end
end BarrierRoundTrip.Paired
#print axioms BarrierRoundTrip.Paired.promise
#print axioms BarrierRoundTrip.Paired.kernel
