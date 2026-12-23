import UOrbit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-! No distinguished initial colouring is assumed. The exact loss in
the number of tested active colourings is 0 or 6!, even if many of the
commuting backgrounds pass. A regular passive colour has 6! possible
values when its test passes, and no possible value when its test fails. -/
namespace KnotRoundTrip.Next.Universal.Frame
open scoped Classical
noncomputable section
variable {I : Type}
abbrev Label (I : Type) := Name I → S
def base (idx : I → Fin 5) : Label I := Sum.elim ref (ref ∘ idx)
def orbit (idx : I → Fin 5) (p : S) : Label I := fun i => conj p (base idx i)
def flat (x : Label I) := ∀ j k, joins (x j) (x k)
def passes (idx : I → Fin 5) (x : Label I) :=
  Valid (fun i => x (.inl i)) ∧
  (∀ i, Active (x (.inr i))) ∧
  ∀ i k, joins (x (.inr i)*x (.inl (idx i))) (x k)

theorem normal_form {idx : I → Fin 5} {x : Label I} (h : passes idx x) :
    flat x ∨ ∃ p : S, x=orbit idx p := by
  rcases normal h.1 with q|⟨p,g⟩
  · have right (i : I) (j : Fin 5) : joins (x (.inr i)) (x (.inl j)) :=
      cancel (h.2.2 i (.inl j)) (q _ _)
    left
    rintro (a|b) (c|d)
    · exact q a c
    · exact symm (right _ _)
    · exact right _ _
    · exact cancel (h.2.2 b (.inr d)) (symm (right _ _))
  right
  refine ⟨p,?_⟩
  funext j
  cases j with
  | inl k => exact g k
  | inr k =>
    apply pin p (x (.inr k)) (idx k)
    intro j
    rw [← g,← g]
    exact h.2.2 k _

theorem included (idx : I → Fin 5) (p : S) : passes idx (orbit idx p) := by
  refine ⟨valid_move reference p,fun i => transported (reference.tag (idx i)) p,?_⟩
  intro i k
  change joins (conj p (ref (idx i))*conj p (ref (idx i))) _
  rw [square (transported (reference.tag _) p)]
  simp [joins]

theorem separate (idx : I → Fin 5) : Function.Injective (orbit idx) := by
  intro p q e
  exact faithful p q fun i => congrFun e (.inl i)

theorem nonflat (idx : I → Fin 5) (p : S) : ¬flat (orbit idx p) := by
  intro h
  exact not_quiet (fun i j => (transfer p _ _).mp (h (.inl i) (.inl j)))

def satisfies (x : Label I) (w v : Word (Name I)) (y : S) :=
  value x (comm w v)*y=y

theorem probe (x : Label I) (w v : Word (Name I)) (y : S) :
    satisfies x w v y ↔ joins (value x w) (value x v) := by
  rw [satisfies,action]
  set u := value x w
  set z := value x v
  have e : ∀ g : S, g*y=y ↔ g=1 := fun g =>
    ⟨fun q => mul_right_cancel (b:=y) (q.trans (one_mul y).symm),fun e => by rw [e,one_mul]⟩
  rw [e,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]
  rfl

theorem cubic (x : Label I) (i j k : Name I) (y : S) :
    satisfies x [(i,true)] [(j,true),(k,true),(j,true),(k,true),(j,true),(k,true)] y ↔
      joins (x i) ((x j*x k)^3) := by
  rw [probe]
  simp [value,factor,pow_succ,mul_assoc]

theorem tie (x : Label I) (i j k : Name I) (y : S) :
    satisfies x [(i,true),(j,true)] [(k,true)] y ↔ joins (x i*x j) (x k) := by
  rw [probe]
  simp [value,factor]

variable [Fintype I]
def inputs (idx : I → Fin 5) := Finset.univ.filter (passes idx)
def held (idx : I → Fin 5) (P : Label I → Prop) := (inputs idx).filter P

theorem missing (idx : I → Fin 5) (P : Label I → Prop)
    (background : ∀ x : Label I, flat x → P x)
    (good : Prop) (exact' : ∀ p : S, P (orbit idx p) ↔ good) :
    (inputs idx).card=(held idx P).card+(if good then 0 else 720) := by
  have eq : (inputs idx).filter (fun x => ¬P x) =
      if good then ∅ else Finset.univ.image (orbit idx) := by
    ext x
    simp only [inputs,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,v⟩
      rcases normal_form u with f|⟨p,rfl⟩
      · exact (v (background _ f)).elim
      rw [ite_eq_right (mt (exact' p).mpr v)]
      exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    by_cases a : good
    · rw [ite_eq_left a];simp
    rw [ite_eq_right a]
    intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨included _ _,mt (exact' _).mp a⟩
  have b := Finset.card_filter_add_card_filter_not (s:=inputs idx) P
  rw [eq] at b
  unfold held
  rw [← b]
  by_cases v : good
  · simp [v]
  rw [ite_eq_right v,ite_eq_right v,Finset.card_image_of_injective _ (separate idx),
    Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rfl

theorem typed (idx : I → Fin 5) (P : Label I → Prop)
    (background : ∀ x : Label I, flat x → P x)
    (good : Prop) (exact' : ∀ p : S, P (orbit idx p) ↔ good) (t : ℕ) :
    720^t*(inputs idx).card=720^t*(held idx P).card+(if good then 0 else 720^(t+1)) := by
  rw [missing idx P background good exact',mul_add,pow_succ]
  split <;> simp

end
end KnotRoundTrip.Next.Universal.Frame
