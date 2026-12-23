import Weave.Cauchy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! Exact truth-table accounting for the eight-row Cauchy test. The local
property below reads one designated block of 64 Boolean function values.
This does not assume any algorithm for obtaining the values from SAT inputs. -/
namespace LocalNatural
open Weave.OddCube Weave.Cauchy
open Weave.SharedFaces (all8)

abbrev Block := Corner → Filling

/-- Same fold as SecondExchange.total, without importing the SAT machinery. -/
def total (f : Filling) (G : Block) : BitVec 12 :=
  all8.foldr (fun i t => encode (conv f (G i)) ^^^ t) 0

def rowXor (G : Block) : List Corner → Filling
  | [] => fun _ => false
  | i :: is => fun j => bitXor (G i j) (rowXor G is j)

private theorem fold_eq (f : Filling) (G : Block) (l : List Corner) :
    l.foldr (fun i t => encode (conv f (G i)) ^^^ t) (0 : BitVec 12) =
      encode (conv f (rowXor G l)) := by
  induction l with
  | nil =>
    rw [rowXor,conv_const]
    simp only [Bool.and_false]
    rfl
  | cons i is ih =>
    rw [List.foldr_cons,ih,rowXor,conv_xor_right,encode_xor]

private theorem parity_eq (G : Block) (j : Corner) :
    rowXor G all8 j = parity (fun i => G i j) := by
  have rearrange : ∀ a b c d e f g h : Bool,
      bitXor a (bitXor b (bitXor c (bitXor d (bitXor e (bitXor f (bitXor g (bitXor h false))))))) =
      bitXor (bitXor (bitXor a b) (bitXor c d)) (bitXor (bitXor e f) (bitXor g h)) := by
    decide
  exact rearrange (G (false,false,false) j) (G (false,false,true) j)
    (G (false,true,false) j) (G (false,true,true) j)
    (G (true,false,false) j) (G (true,false,true) j)
    (G (true,true,false) j) (G (true,true,true) j)

theorem accept_iff {f : Filling} (hf : Odd f) (G : Block) :
    total f G = 1 ↔ ∀ j, Odd (fun i => G i j) := by
  rw [total,fold_eq,encode_eq_one]
  have key : conv f (rowXor G all8) = (fun _ => true) ↔ rowXor G all8 = (fun _ => true) :=
    ⟨fun h => conv_cancel_left hf (h.trans (conv_true hf).symm),
      fun h => by rw [h,conv_true hf]⟩
  rw [key,funext_iff]
  exact forall_congr' fun j => by rw [parity_eq]; rfl

abbrev Seven := {i : Corner // i ≠ origin}
abbrev Free := Seven → Filling

private def pad (G : Free) : Block :=
  fun i => if h : i = origin then (fun _ => false) else G ⟨i,h⟩

def complete (G : Free) : Block :=
  fun i => if i = origin then (fun j => !(rowXor (pad G) all8.tail j)) else pad G i

theorem complete_accepts {f : Filling} (hf : Odd f) (G : Free) : total f (complete G) = 1 := by
  apply (accept_iff hf _).mpr
  intro j
  rw [Odd,← parity_eq]
  change bitXor (!(rowXor (pad G) all8.tail j)) (rowXor (pad G) all8.tail j) = true
  cases rowXor (pad G) all8.tail j <;> rfl

/-- Seven rows are free and the eighth is forced at every column. -/
def freeEquiv {f : Filling} (hf : Odd f) : {G : Block // total f G = 1} ≃ Free where
  toFun G i := G.val i.val
  invFun U := ⟨complete U, complete_accepts hf U⟩
  left_inv := by
    rintro ⟨G,h⟩
    apply Subtype.ext
    change complete (fun i => G i.val) = G
    funext i j
    by_cases hi : i = origin
    · subst i
      have o := (accept_iff hf G).mp h j
      rw [Odd,← parity_eq] at o
      change bitXor (G origin j) (rowXor G all8.tail j) = true at o
      change (!(rowXor G all8.tail j)) = G origin j
      exact (by decide : ∀ a b : Bool, bitXor a b = true → (!b) = a) _ _ o
    · simp [complete,pad,hi]
  right_inv := by
    intro U
    funext i
    change complete U i.val = U i
    simp [complete,pad,i.property]

theorem density {f : Filling} (hf : Odd f) :
    Fintype.card {G : Block // total f G = 1} = 2^56 ∧
    Fintype.card Block = 2^64 := by
  have width : Fintype.card Corner = 8 := by decide
  have small : Fintype.card Seven = 7 := by decide
  have words : Fintype.card Filling = 2^8 := by
    change Fintype.card (Corner → Bool) = 2^8
    rw [Fintype.card_fun,width,Fintype.card_bool]
  constructor
  · rw [Fintype.card_congr (freeEquiv hf)]
    change Fintype.card (Seven → Filling) = 2^56
    rw [Fintype.card_fun,small,words]
    rfl
  · change Fintype.card (Corner → Filling) = 2^64
    rw [Fintype.card_fun,width,words]
    rfl

/-- Only three bit equalities and two conjunctions, independently of
the number of padding bits. Every designated slice passes. -/
def easy {X : Type} (_ : X) (i j : Corner) : Bool :=
  (i.1 == j.1) && (i.2.1 == j.2.1) && (i.2.2 == j.2.2)

theorem simple {f : Filling} (hf : Odd f) {X : Type} (x : X) :
    total f (easy x) = 1 := by
  apply (accept_iff hf _).mpr
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- Arbitrary fixed distinct addresses do not restore usefulness. Any
passing local table has an extension supported on at most its 64 addresses.
For n-bit words each positive term is just equality to a fixed word. -/
theorem sparse {X : Type} [DecidableEq X] (place : Corner × Corner ↪ X) (G : Block) :
    ∃ selected : Finset X, selected.card ≤ 64 ∧
      ∀ i j, decide (place (i,j) ∈ selected) = G i j := by
  let sites := Finset.univ.filter (fun p : Corner × Corner => G p.1 p.2 = true)
  refine ⟨sites.image place, Finset.card_image_le.trans ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by decide)
  · intro i j
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨p,hp,eq⟩
      have same := place.injective eq
      subst p
      exact (Finset.mem_filter.mp hp).2
    · exact fun h => ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

end LocalNatural

#print axioms LocalNatural.accept_iff
#print axioms LocalNatural.density
#print axioms LocalNatural.simple
#print axioms LocalNatural.sparse
