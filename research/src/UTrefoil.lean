import UQuandle
import Mathlib.Data.Finset.Card

/-! A local trefoil is a weight, not an inferred shape of the defect.
Closing only the second strand of σ³ makes a long knot. Each extension
returns the incoming colour. -/
namespace KnotRoundTrip.Next.Universal.Palette

def pow3 (a b : Shade) :=
  let r := B a b
  let s := B r.1 r.2
  B s.1 s.2

def closes (a b : Shade) := (pow3 a b).2=b

theorem returns (a b : Shade) (h : closes a b) : (pow3 a b).1=a := by
  let t := op a b
  change op t a=b at h
  change op (op t a) t=a
  have e := distribute t a t
  rw [idempotent] at e
  rw [← e,show op a t=b from twice a b,← h,twice]

def accepts (i j : Fin 15) : Bool :=
  decide (∀ k, conj (conj (label i) (label j)) (label i) k=label j k)

theorem check (i j : Fin 15) : accepts i j=true ↔ closes (.inl (edge i)) (.inl (edge j)) := by
  rw [accepts,decide_eq_true_iff]
  constructor
  · exact fun h => congrArg Sum.inl (Subtype.ext (Equiv.ext h))
  intro h k
  exact congrArg (fun x : Edge => x.val k) (Sum.inl.inj h)

def acceptable (i : Fin 15) := (List.finRange 15).filter (accepts i)
set_option maxRecDepth 8192 in
theorem nine : ∀ i, (acceptable i).length=9 := by decide +kernel

open scoped Classical
noncomputable section

def fillings (a : Shade) := Finset.univ.filter (closes a)
def shown (i : Fin 15) : Shade := .inl (edge i)
theorem injects : Function.Injective shown := fun _ _ h => indexing.injective (Sum.inl.inj h)
set_option maxHeartbeats 800000 in
theorem active (i : Fin 15) : (fillings (shown i)).card=9 := by
  have e : fillings (shown i)=(acceptable i).toFinset.image shown := by
    ext y
    simp only [fillings,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      List.mem_toFinset,acceptable,List.mem_filter,List.mem_finRange]
    cases y with
    | inl a =>
      obtain ⟨j,rfl⟩ := indexing.surjective a
      constructor
      · intro h;exact ⟨j,(check _ _).mpr h,rfl⟩
      · rintro ⟨u,h,e⟩
        rw [← e];exact (check _ _).mp h
    | inr a =>
      constructor
      · intro h
        change (Sum.inl _ : Shade)=Sum.inr a at h
        cases h
      · rintro ⟨u,_,e⟩;unfold shown at e;cases e
  have unique : (acceptable i).Nodup := (List.nodup_finRange 15).filter _
  rw [e,Finset.card_image_of_injective _ injects,List.toFinset_card_of_nodup unique,nine]

theorem passive (p : S) : fillings (.inr p)={.inr p} := by
  ext b
  rw [fillings,Finset.mem_filter,Finset.mem_singleton]
  simp only [Finset.mem_univ,true_and]
  change op (op (.inr p) b) (.inr p)=b ↔ _
  rw [trivial]
  cases b with
  | inl a => exact iff_of_false (by intro h;cases h) (by intro h;cases h)
  | inr x => rw [trivial,eq_comm]

theorem count (a : Shade) :
    (fillings a).card=match a with | .inl _ => 9 | .inr _ => 1 := by
  cases a with
  | inl x => obtain ⟨i,rfl⟩ := indexing.surjective x;exact active _
  | inr y => rw [passive,Finset.card_singleton]

end
end KnotRoundTrip.Next.Universal.Palette
