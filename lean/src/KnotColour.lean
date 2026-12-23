import KnotPrefix
import KnotNine

/-! Braid relation on triples of vector colours over F₃. This does not
treat an unrestricted matrix switch as a classical knot colouring. -/
namespace KnotRoundTrip.Three
noncomputable section
variable {I : Type}
abbrev Triple (I : Type) := V I × V I × V I

def one (A : V I →ₗ[K] V I) (t : Triple I) : Triple I :=
  let d := A (t.1-t.2.1)
  (t.1+d,t.2.1+d,t.2.2)
def two (A : V I →ₗ[K] V I) (t : Triple I) : Triple I :=
  let d := A (t.2.1-t.2.2)
  (t.1,t.2.1+d,t.2.2+d)
def rule (A : V I →ₗ[K] V I) :=
  ∀ t, one A (two A (one A t))=two A (one A (two A t))
def loss (A : V I →ₗ[K] V I) (x : V I) := A x-A (A (A x))

theorem computed (A : V I →ₗ[K] V I) (x y z : V I) :
    one A (two A (one A (x,y,z)))-two A (one A (two A (x,y,z))) =
      (loss A (x-y),loss A (x-y)+loss A (z-y),loss A (z-y)) := by
  simp only [one,two,Prod.mk_sub_mk,Prod.mk.injEq,loss,map_add,map_sub]
  refine ⟨?_,?_,?_⟩ <;> abel

theorem rule_iff (A : V I →ₗ[K] V I) : rule A ↔ cubic A := by
  constructor
  · intro r x
    have h := computed A x 0 0
    rw [r,sub_self,sub_zero] at h
    have e : 0=loss A x := congrArg Prod.fst h
    exact (sub_eq_zero.mp e.symm).symm
  · rintro c ⟨x,y,z⟩
    rw [← sub_eq_zero,computed]
    simp [loss,c _]

theorem single {n : ℕ} {c p : Equiv.Perm (Fin (n+1))} (order : CycleOrder c)
    (orbit : ∀ i j, ∃ k : ℕ, p^[k] i=j) : rule (change p) ↔ p=c :=
  (rule_iff _).trans (exact order (transitive _ orbit))

end
end KnotRoundTrip.Three
