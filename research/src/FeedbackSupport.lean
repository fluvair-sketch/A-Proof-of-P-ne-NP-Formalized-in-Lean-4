import FeedbackShort
import FeedbackParallel

/-! Every negative cycle can be certified using at most four literal challenge rows per coordinate of a shortest cycle. We count both input rows and their two actual returned failure rows, deduplicated. No union cost is assigned to the codes themselves. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

variable {a d : W → W}
def operation (w : ℕ) (a d : W → W) : Network (Fin w) :=
  fun x => take w (d (a (word x)))
structure Ring (w : ℕ) (a d : W → W) where
  n : ℕ
  pos : 0<n
  steps : ℕ → Atom (Fin w)
  chain : circuit (operation w a d) steps n
  simple : Function.Injective (fun i : Fin n => (steps i).1)
  signs : List Bool
  signed : Route (operation w a d) (steps 0) (opp (steps 0)) signs
  size : signs.length=n
  reversal : signs.count true%2=1
  first : Fin n → Bits (Fin w)
  second : Fin n → Bits (Fin w)
  change : ∀ i, toggle (first i) (second i) (steps i).1 ∧
    first i (steps i).1=(steps i).2 ∧
    operation w a d (first i) (steps (i.val+1)).1=(steps (i.val+1)).2 ∧
    operation w a d (first i) (steps (i.val+1)).1≠operation w a d (second i) (steps (i.val+1)).1

theorem raw_ring (h : ¬∃ x, operation w a d x=x) : Nonempty (Ring w a d) := by
  obtain ⟨n,v,w,k,l,_,g,u,t,y⟩ := short h
  choose x q f using fun i : Fin n => k.1 i i.isLt
  exact ⟨n,l,v,k,g,w,u,t,y,x,q,f⟩
theorem ring (h : Legal p S a d) : Nonempty (Ring (Shore.width p) a d) :=
  raw_ring (no_fixed h)

namespace Ring
variable (b : Ring w a d)
def inputs := Finset.univ.biUnion (fun i => ({word (b.first i),word (b.second i)} : Finset W))
def failures := b.inputs.image (fun x => d (a x))
def rows := b.inputs ∪ b.failures

theorem length : b.n≤w := by
  have q := Fintype.card_le_of_injective _ b.simple
  rwa [Fintype.card_fin,Fintype.card_fin] at q
theorem used : b.inputs.Nonempty :=
  ⟨_,Finset.mem_biUnion.mpr ⟨⟨0,b.pos⟩,Finset.mem_univ _,Finset.mem_insert_self ..⟩⟩
theorem bound : b.inputs.card≤2*w ∧ b.failures.card≤2*w ∧
    b.rows.card≤4*w := by
  have h : b.inputs.card≤2*w := by
    have k := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin b.n))
      (fun i => ({word (b.first i),word (b.second i)} : Finset W)) 2
      (fun _ _ => Finset.card_le_two)
    rw [Finset.card_univ,Fintype.card_fin] at k
    exact k.trans (by have v := b.length; omega)
  have m : b.failures.card≤2*w := Finset.card_image_le.trans h
  exact ⟨h,m,(Finset.card_union_le _ _).trans (by omega)⟩
theorem actual {x : W} (t : x∈b.inputs) : x.length=w := by
  obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp t
  rcases Finset.mem_insert.mp v with rfl|v
  · exact nbits _
  rw [Finset.mem_singleton.mp v];exact nbits _
theorem proper (b : Ring (Shore.width p) a d) (h : Legal p S a d) : ∀ x∈b.rows, x.length=Shore.width p := by
  intro x t
  rcases Finset.mem_union.mp t with l|l
  · exact b.actual l
  obtain ⟨r,u,rfl⟩ := Finset.mem_image.mp l
  exact (new_row h (b.actual u)).1
theorem avoids (b : Ring (Shore.width p) a d) (h : Legal p S a d) : Disjoint b.failures S.toFinset := by
  apply Finset.disjoint_left.mpr
  intro y t m
  obtain ⟨r,u,rfl⟩ := Finset.mem_image.mp t
  exact (new_row h (b.actual u)).2 (List.mem_cons_of_mem _ (List.mem_toFinset.mp m))
theorem distinct (i : Fin b.n) :
    d (a (word (b.first i)))≠d (a (word (b.second i))) := by
  intro t
  have e := (b.change i).2.2.2
  unfold operation at e;exact e (by rw [t])
end Ring

end Native

end
end KnotRoundTrip.Next.Feedback
