import NativeRecurrence

/-! # What can change a repair bit?

A packet is tested against the given relation. The caller does not supply
an acceptance bit. `R` may describe the original query or one fixed
child. These are distinct tests unless the query forces that child.
-/
namespace TrueFlag
open scoped Classical
noncomputable section
variable {W : Type}

def hit (R : W → Prop) (H : List W) := decide (∃ w ∈ H, R w)

theorem checked (R : W → Prop) (H : List W) : hit R H=true ↔ ∃ w ∈ H, R w :=
  decide_eq_true_iff

theorem empty (R : W → Prop) : hit R [] = false := by simp [hit]

theorem append (R : W → Prop) (H K : List W) : hit R (H++K) = (hit R H || hit R K) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checked,Bool.or_eq_true,List.mem_append]
  constructor
  · rintro ⟨w,h,ok⟩;rcases h with h|h
    · exact Or.inl ⟨w,h,ok⟩
    · exact Or.inr ⟨w,h,ok⟩
  · rintro (⟨w,h,ok⟩|⟨w,h,ok⟩)
    · exact ⟨w,Or.inl h,ok⟩
    · exact ⟨w,Or.inr h,ok⟩

theorem persists (R : W → Prop) {H K : List W} (sub : H ⊆ K) (pos : hit R H=true) :
    hit R K=true := by
  obtain ⟨w,h,ok⟩ := (checked _ _).mp pos
  exact (checked _ _).mpr ⟨w,sub h,ok⟩

theorem fixed (R : W → Prop) {H K : List W} (a : H.Perm K) : hit R H=hit R K := by
  apply Bool.eq_iff_iff.mpr;rw [checked,checked]
  exact ⟨fun ⟨w,h,k⟩ => ⟨w,a.mem_iff.mp h,k⟩,fun ⟨w,h,k⟩ => ⟨w,a.mem_iff.mpr h,k⟩⟩

def pulse (R : W → Prop) (H K : List W) := hit R H ^^ hit R (H++K)

theorem transition (R : W → Prop) (H K : List W) :
    pulse R H K = (hit R K && !(hit R H)) := by
  rw [pulse,append];exact (by decide : ∀ x y : Bool, (x ^^ (x || y)) = (y && !x)) _ _

theorem meaning (R : W → Prop) (H K : List W) : pulse R H K=true ↔
    (∃ w ∈ K, R w) ∧ ∀ v ∈ H, ¬R v := by simp [transition,hit]

theorem one_shot (R : W → Prop) (H K B C : List W) (first : pulse R H K=true) :
    pulse R (H++K++B) C=false := by
  have hk : hit R K=true := (checked _ _).mpr ((meaning _ _ _).mp first).1
  rw [transition,append,append,hk];simp

/-- An append-only replay can never make a positive flag negative, nor can
it change the flag even once on a closed loop with equal endpoint bits. -/
theorem no_loop (R : W → Prop) (H K B : List W)
    (closed : hit R (H++K++B)=hit R H) : hit R (H++K)=hit R H := by
  rw [append,append] at closed;rw [append]
  exact (by decide : ∀ x y z : Bool, (x || y || z)=x → (x || y)=x) _ _ _ closed

/-- Duplicating or replaying valid answers already in H is not a repair. -/
theorem old (R : W → Prop) (H K : List W) (seen : K ⊆ H) : pulse R H K=false := by
  rw [transition]
  cases e : hit R K
  · rfl
  · rw [persists R seen e];rfl

/-- At a genuinely exclusive slot zero the slot test and the original
source test agree on *every candidate*, not just on one chosen witness. -/
theorem exclusive (R : W → Prop) (left : W → Prop) (H : List W)
    (only : ∀ w, R w → left w) : hit (fun w => R w ∧ left w) H = hit R H := by
  have e : (fun w => R w ∧ left w) = R := by
    funext w;exact propext ⟨And.left,fun h => ⟨h,only w h⟩⟩
  rw [e]
end
end TrueFlag
