import UQuandle
import Mathlib.Data.Fintype.BigOperators

/-! A 38-colour quandle. The first copy of the 15 swaps is active.
The second copy and eight isolated colours are passive. A nonidentity
product of two transpositions fixes exactly 11 passive colours. -/
namespace KnotRoundTrip.Next.Universal.Small
open Palette (Edge edge indexing labels label)
open Frame (Active)
abbrev Passive := Edge ⊕ Fin 8
abbrev Shade := Edge ⊕ Passive
abbrev C := Fin 15

theorem cardA : Fintype.card Edge=15 := by
  rw [← Fintype.card_congr labels,Fintype.card_fin]
theorem cardP : Fintype.card Passive=23 := by
  rw [Fintype.card_sum,cardA,Fintype.card_fin]
theorem card : Fintype.card Shade=38 := by rw [Fintype.card_sum,cardA,cardP]

def twist (p : S) (a : Edge) : Edge := ⟨conj p a.val,Frame.transported a.property p⟩
def act (p : S) : Passive → Passive := Sum.map (twist p) id
def move (p : S) : Shade → Shade := Sum.map (twist p) (act p)
def flux : Shade → S := Sum.elim Subtype.val (fun _ => 1)
def op (x y : Shade) := move (flux x) y
def B (x y : Shade) := (op x y,x)
theorem idle (x : Shade) : move 1 x=x := by
  rcases x with a|(b|c) <;> simp [move,twist,act,conj]
theorem times (p q : S) (x : Shade) : move p (move q x)=move (p*q) x := by
  rcases x with a|(b|c) <;> simp [move,twist,act,nest]
theorem tracks (p : S) (x : Shade) : flux (move p x)=conj p (flux x) := by
  cases x <;> simp [flux,move,twist,conj]
theorem idem (x : Shade) : op x x=x := by
  rcases x with a|(b|c) <;> simp [op,move,flux,twist,act,conj]
theorem square (x : Shade) : flux x*flux x=1 := by
  cases x with
  | inl a => exact Frame.square a.property
  | inr a => exact one_mul _
theorem twice (x y : Shade) : op x (op x y)=y := by
  rw [op,op,times,square,idle]
theorem sd (x y z : Shade) : op x (op y z)=op (op x y) (op x z) := by
  unfold op;rw [tracks,times,times,conj,inv_mul_cancel_right]
theorem over (p : Passive) (x : Shade) : op (.inr p) x=x := idle _
theorem test (x : Shade) (p : Passive) :
    B (B x (.inr p)).1 (B x (.inr p)).2=(x,.inr (act (flux x) p)) :=
  Prod.ext (over (act (flux x) p) x) rfl

/-- Packed table for small kernel calculations. Every entry is certified
against the actual transpositions as permutations on Fin 6. -/
def packed : ℕ :=
  0xecdab9786534210cde9ab678523410decb9a867542310a9cbed576813240bd9eac856741230ebadc987564312076c5a98edb032148d6b59e7ca40213e87ba5dc6943012edc876ba954320132c1a907654edb84d2b198065e3ca7e43ba18705dc296edc4328760ba915edcba9432187650
def mul (i j : C) : C :=
  ⟨(packed >>> (4*(15*i.val+j.val)))%16%15,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
theorem exact (i j : C) : twist (label i) (edge j)=edge (mul i j) := by
  have table : ∀ i j k, conj (label i) (label j) k=label (mul i j) k := by decide +kernel
  exact Subtype.ext (Equiv.ext (table i j))

theorem read (i j : C) : op (.inl (edge i)) (.inl (edge j))=.inl (edge (mul i j)) :=
  congrArg Sum.inl (exact i j)

theorem silent (x : Edge) : x.val≠1 := by
  obtain ⟨i,rfl⟩ := indexing.surjective x
  have non : ∀ i, ∃ j, label i j≠j := by decide +kernel
  obtain ⟨j,h⟩ := non i
  exact fun e => h (congrArg (fun g : S => g j) e)

theorem code {x : Shade} {a : Edge} (e : flux x=a.val) : x=.inl a := by
  cases x with
  | inl x => exact congrArg Sum.inl (Subtype.ext e)
  | inr x => exact (silent a e.symm).elim

def count (i j : C) :=
  ((List.finRange 15).filter (fun k => decide (mul i (mul j k)=k))).length

set_option maxRecDepth 8192 in
theorem fixed : ∀ i j, count i j=(if i=j then 15 else 3) := by decide +kernel

theorem mult (p q : S) (a : Edge) : twist (p*q) a=twist p (twist q a) := by
  exact Subtype.ext (nest _ _ _).symm

open scoped Classical
noncomputable section

def index : C ⊕ Fin 8 ≃ Passive := Equiv.sumCongr labels (Equiv.refl _)
def activeFixed (g : S) := Finset.univ.filter fun a : Edge => twist g a=a
def fixes (g : S) := Finset.univ.filter fun a : Passive => act g a=a

theorem affected (i j : C) : (activeFixed (label i*label j)).card=count i j := by
  let L := (List.finRange 15).filter (fun k => decide (mul i (mul j k)=k))
  have e : activeFixed (label i*label j)=L.toFinset.image edge := by
    ext a
    obtain ⟨k,rfl⟩ := indexing.surjective a
    rw [activeFixed,Finset.mem_filter,mult,exact,exact,indexing.injective.eq_iff,
      Finset.mem_image]
    simp [L,indexing.injective.eq_iff]
  have nd : L.Nodup := (List.nodup_finRange 15).filter _
  rw [e,Finset.card_image_of_injective _ indexing.injective,List.toFinset_card_of_nodup nd]
  rfl

theorem split (g : S) : (fixes g).card=(activeFixed g).card+8 := by
  let a := (activeFixed g).image (fun x => Sum.inl x : Edge → Passive)
  let b := Finset.univ.image (fun i => Sum.inr i : Fin 8 → Passive)
  have dis : Disjoint a b := by
    rw [Finset.disjoint_left];intro x h k
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp k
    cases e
  have e : fixes g=a∪b := by
    ext x
    rw [fixes,Finset.mem_filter]
    cases x <;> simp [act,a,b,activeFixed]
  rw [e,Finset.card_union_of_disjoint dis]
  unfold a b
  rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ,Fintype.card_fin]

theorem weight (a b : Edge) : (fixes (a.val*b.val)).card=if a=b then 23 else 11 := by
  obtain ⟨i,rfl⟩ := indexing.surjective a
  obtain ⟨j,rfl⟩ := indexing.surjective b
  change (fixes (label i*label j)).card=_
  rw [split,affected,fixed]
  simp only [indexing.injective.eq_iff]
  split <;> rfl

end
end KnotRoundTrip.Next.Universal.Small
