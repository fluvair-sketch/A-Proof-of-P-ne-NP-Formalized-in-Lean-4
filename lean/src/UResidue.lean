import UMixed
import UClip
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The same local modulus 11 removes both unwanted types on the
test strands and impossible test words. No large, growing base. -/
namespace KnotRoundTrip.Next.Universal.Small
open Frame (joins)
open Palette (Edge)
open scoped Classical
noncomputable section
abbrev F := ZMod 11
def commutator (p q : S) := p*q*p⁻¹*q⁻¹

theorem trivial (p q : S) : commutator p q=1 ↔ joins p q := by
  rw [commutator,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]
  rfl

theorem free : (fixes 1).card=23 := by
  have e : fixes 1=Finset.univ := by
    ext x
    rw [fixes,Finset.mem_filter]
    cases x <;> simp [act,twist,conj]
  rw [e,Finset.card_univ,cardP]

theorem price (a b : Edge) :
    ((fixes (a.val*b.val)).card : F)=(if a.val*b.val=1 then 1 else 0) := by
  rw [weight]
  by_cases eq : a=b
  · subst b
    rw [ite_eq_left rfl,Frame.square a.property,ite_eq_left rfl]
    decide +kernel
  have ne : a.val*b.val≠1 := by
    intro e
    apply eq
    exact Subtype.ext (mul_right_cancel (b:=b.val) (e.trans (Frame.square b.property).symm))
  rw [ite_eq_right eq,ite_eq_right ne]
  decide +kernel

theorem left (x : Shade) (g : S) :
    ((fixes (commutator (flux x) g)).card : F)=(if joins (flux x) g then 1 else 0) := by
  simp only [←trivial]
  cases x with
  | inl x =>
    have eq : commutator x.val g=x.val*(twist g x).val := by
      change x.val*g*x.val⁻¹*g⁻¹=x.val*(g*x.val*g⁻¹)
      rw [Frame.inv x.property];group
    change ((fixes (commutator x.val g)).card : F)=if commutator x.val g=1 then 1 else 0
    rw [eq];exact price x (twist g x)
  | inr x =>
    have e : commutator (flux (.inr x)) g=1 := by simp [commutator,flux]
    rw [e,free,ite_eq_left rfl];decide +kernel

theorem right (g : S) (x : Shade) :
    ((fixes (commutator g (flux x))).card : F)=(if joins g (flux x) then 1 else 0) := by
  simp only [←trivial]
  cases x with
  | inl x =>
    have eq : commutator g x.val=(twist g x).val*x.val := by
      change g*x.val*g⁻¹*x.val⁻¹=g*x.val*g⁻¹*x.val
      rw [Frame.inv x.property]
    change ((fixes (commutator g x.val)).card : F)=if commutator g x.val=1 then 1 else 0
    rw [eq];exact price (twist g x) x
  | inr x =>
    have e : commutator g (flux (.inr x))=1 := by simp [commutator,flux]
    rw [e,free,ite_eq_left rfl];decide +kernel

theorem selector (x : Shade) : ((solutions x).card : F)=if live x then 0 else 1 := by
  rw [(weight33 x).1]
  cases live x <;> decide +kernel

variable {I : Type}
def result (idx : I → Fin 5) (x : Tuple I) (j : Test I) :=
  commutator (probe idx x j).1 (probe idx x j).2

theorem local_value (idx : I → Fin 5) (x : Tuple I) (j : Test I) :
    ((fixes (result idx x j)).card : F)=
      if joins (probe idx x j).1 (probe idx x j).2 then 1 else 0 := by
  rcases j with i|⟨i,j⟩
  · fin_cases i <;> simp only [result,probe,instruction,data] <;> apply left
  exact right _ (x j)

variable [Fintype I]
def productWeight (idx : I → Fin 5) (x : Tuple I) : F :=
  ∏ j, ((fixes (result idx x j)).card : F)

theorem filter (idx : I → Fin 5) (x : Tuple I) :
    productWeight idx x=if Checks idx x then 1 else 0 := by
  unfold productWeight
  by_cases v : Checks idx x
  · rw [ite_eq_left v]
    exact Finset.prod_eq_one fun j _ => (local_value idx x j).trans (ite_eq_left (v j))
  rw [ite_eq_right v]
  obtain ⟨j,t⟩ := not_forall.mp v
  exact Finset.prod_eq_zero (Finset.mem_univ j) ((local_value idx x j).trans (ite_eq_right t))

def response (idx : I → Fin 5) (P : Tuple I → Prop) : F :=
  ∑ x, if P x then productWeight idx x else 0

def set (idx : I → Fin 5) := Finset.univ.filter (Checks idx)
theorem cardinal (idx : I → Fin 5) (P : Tuple I → Prop) :
    response idx P=(((set idx).filter P).card:F) := by
  rw [response,set,Finset.filter_filter,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro x _
  rw [filter]
  by_cases p : P x <;> by_cases t : Checks idx x <;> simp [p,t]

theorem lost (idx : I → Fin 5) (P : Tuple I → Prop)
    (quiet : ∀ x, Quiet x → P x) (good : Prop)
    (correct : ∀ p, P (shifted idx p) ↔ good) :
    response idx (fun _ => True)=response idx P+(if good then 0 else 5) := by
  have bad : (set idx).filter (fun x => ¬P x)=
      if good then ∅ else Finset.univ.image (shifted idx) := by
    ext x
    simp only [set,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,v⟩
      rcases mixed u with t|⟨p,rfl⟩
      · exact (v (quiet x t)).elim
      rw [ite_eq_right (mt (correct p).mpr v)]
      exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    by_cases a : good
    · rw [ite_eq_left a];simp
    rw [ite_eq_right a]
    intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨shifted_pass _ _,mt (correct _).mp a⟩
  have m := Finset.card_filter_add_card_filter_not (s:=set idx) P
  rw [bad] at m
  have ok (P : Tuple I → Prop) (h : ∀ x, P x) :
      response idx P=((set idx).card:F) := by
    rw [cardinal]
    exact congrArg (fun s : Finset (Tuple I) => (s.card:F))
      (Finset.filter_true_of_mem (fun y _ => h y))
  rw [ok _ (fun _ => True.intro),cardinal,← m,Nat.cast_add]
  by_cases v : good
  · simp [v]
  rw [ite_eq_right v,ite_eq_right v,Finset.card_image_of_injective _ (simple idx),
      Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  have five : ((Nat.factorial 6:ℕ):F)=5 := by decide +kernel
  rw [five]
end
end KnotRoundTrip.Next.Universal.Small
