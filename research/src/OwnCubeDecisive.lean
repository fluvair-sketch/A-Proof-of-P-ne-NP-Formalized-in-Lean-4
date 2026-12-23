import OwnCubeBefore
import CubeByte

/-! The Boolean operations preserving a two-premise Horn
implication are the two constants and conjunctions over nonempty
fixed subfamilies. This proof works without assuming symmetric,
monotone, self-dual, or idempotent operations. -/
namespace CoastlineQ.Own.Cube.Decisive
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Pinned (GoodAt)
open Quant
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {ι : Type} {f : (ι → Bool) → Bool}
def Law (f : (ι → Bool) → Bool) :=
  ∀ a b c : ι → Bool, (∀ i, a i=true ∧ b i=true → c i=true) →
    f a=true ∧ f b=true → f c=true

def Uses (f : (ι → Bool) → Bool) (S : Finset ι) :=
  ∀ a, f a=true ↔ ∀ i∈S, a i=true

def mask (S : Finset ι) := fun i => decide (i∈S)
theorem hit (S : Finset ι) (i : ι) : mask S i=true ↔ i∈S := decide_eq_true_iff

theorem raise (law : Law f) {a b : ι → Bool} (le : ∀ i, a i=true → b i=true)
    (yes : f a=true) : f b=true :=
  law a a b (fun i h => le i h.1) ⟨yes,yes⟩

theorem form [Fintype ι] (law : Law f) :
    (∃ b, ∀ a, f a=b) ∨ ∃ S : Finset ι, S.Nonempty ∧ Uses f S := by
  by_cases nonzero : ∃ a, f a=true
  · let D := Finset.univ.filter (fun S : Finset ι => f (mask S)=true)
    obtain ⟨a,yes⟩ := nonzero
    have top : f (mask Finset.univ)=true :=
      raise law (fun i _ => (hit _ i).mpr (Finset.mem_univ i)) yes
    have good : D.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,top⟩⟩
    obtain ⟨S,m,least⟩ := Finset.exists_min_image D Finset.card good
    have ok := (Finset.mem_filter.mp m).2
    have key : Uses f S := by
      intro v
      constructor
      · intro t i mem
        let T := S.filter (fun j => v j=true)
        have u : f (mask T)=true := law _ _ _ (fun j h =>
          (hit _ j).mpr (Finset.mem_filter.mpr ⟨(hit S j).mp h.1,h.2⟩)) ⟨ok,t⟩
        have size := least T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩)
        have eq : T=S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) size
        exact (Finset.mem_filter.mp (show i∈T from eq.symm ▸ mem)).2
      exact fun success => raise law (fun i h => success i ((hit S i).mp h)) ok
    rcases S.eq_empty_or_nonempty with empty|ne
    · exact Or.inl ⟨true,fun v => (key v).mpr (by simp [empty])⟩
    exact Or.inr ⟨S,ne,key⟩
  exact Or.inl ⟨false,fun v => Bool.eq_false_iff.mpr (fun u => nonzero ⟨v,u⟩)⟩

theorem law_of_uses {S : Finset ι} (support : Uses f S) : Law f := by
  intro a b c h s
  exact (support c).mpr (fun i m => h i ⟨(support a).mp s.1 i m,(support b).mp s.2 i m⟩)

def combine (P : Packet) (f : (ι → Bool) → Bool) (H : ι → BoolInv 2 P.D.toTM.Q) :
    BoolInv 2 P.D.toTM.Q :=
  fun t m a v => f (fun i => H i t m a v)

theorem old {P : Packet} {S : Finset ι} (support : Uses f S)
    (H : ι → BoolInv 2 P.D.toTM.Q) (t : ℕ) (m : Meta P.D.toTM.Q)
    (a : Addr) (v : NativeJoin.Old)
    (agree : ∀ i∈S, NativeJoin.prior (H i) t m a v=true) :
    NativeJoin.prior (combine P f H) t m a v=true := by
  apply (testAllKeep_iff _).mpr
  intro u j
  dsimp only
  split
  · rename_i h
    apply (support _).mpr
    intro i inside
    have before := (testAllKeep_iff _).mp (agree i inside) u j
    dsimp only at before
    rw [ite_eq_left h] at before
    exact before
  rfl

theorem constant {j : ℕ} (A : TM j) (l : ℕ) (size : 7≤(Shore.page A l).length^3)
    {T : Finset Bits} (core : Core (Shore.page A l) T)
    (H : ι → BoolInv 2 (machine A).toTM.Q) (b : Bool) (cf : ∀ a, f a=b) :
    ¬∀ r∈T, GoodAt (Select.packet A l) (combine (Select.packet A l) f H) r := by
  intro all
  let G := Saturation.Byte.tiny b
  have eq : combine (Select.packet A l) f H=inv (Select.packet A l) G := by
    funext t m a v
    exact (cf _).trans (Saturation.Byte.constant _ _ _ _ _ _).symm
  rw [eq] at all
  apply core.whole
  exact ⟨G.encode,(Saturation.Byte.size b).trans_le size,
    fun z hit => (Block.worker A l G z).mpr (all _ (Finset.mem_toList.mp hit))⟩

end
end CoastlineQ.Own.Cube.Decisive
#print axioms CoastlineQ.Own.Cube.Decisive.form
#print axioms CoastlineQ.Own.Cube.Decisive.constant
