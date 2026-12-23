import OwnCubeOriginNames

/-! There are more interchangeable core presentations than
short messages. The presentation may be changed independently in
each address class, preserving all short-code feasibility sets. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

variable {p : Bits} {T : Finset Bits} {I : Type} {g : I → Bits}

def header (p : Bits) := 5*(2*p.length+3)
abbrev Choices (p : Bits) (I : Type) := I → Fin (header p) → Bool

structure Variants (p : Bits) (g : I → Bits) (T : Finset Bits) where
  board : Choices p I → Finset Bits
  names : Choices p I → I → Bits
  change : Choices p I → Bits → Bits
  unique : Function.Injective board
  core : ∀ v, Core p (board v)
  selected : ∀ v, Selected p g (board v) (names v)
  image : ∀ v, board v=T.image (change v)
  size : ∀ v, (board v).card=T.card
  unchanged : ∀ v r, (∀ i, r∉misses p (g i)) → change v r=r
  replay : ∀ v S, S⊆T → cover p (S.image (change v))=cover p S

theorem Classes.variants (h : Classes p g) (valid : p∈Shore.dom) (core : Core p T) :
    Nonempty (Variants p g T) := by
  have many (i : I) :
      Nonempty ((Fin (header p) → Bool) ↪ ↥(misses p (g i))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
    exact h.names valid core i
  let key (i : I) := Classical.choice (many i)
  let name (v : Choices p I) (i : I) := (key i (v i)).val
  let f (v) := rename p g (name v)
  let board (v) := T.image (f v)
  have info (v) := h.replace (name:=name v) core (fun i => (key i (v i)).property)
  refine ⟨⟨board,name,f,?_,fun v => (info v).1,fun v => (info v).2.2.1,
    fun v => rfl,fun v => (info v).2.1,fun v => (info v).2.2.2.1,fun v => (info v).2.2.2.2⟩⟩
  intro v w eq
  funext i
  apply (key i).injective
  apply Subtype.ext
  have one : board v ∩ misses p (g i)={name v i} := (info v).2.2.1.2 i
  have two : board w ∩ misses p (g i)={name w i} := (info w).2.2.1.2 i
  rw [eq,two,Finset.singleton_inj] at one
  exact one.symm

open Bundle (pad padded stride)
variable [Fintype I]

theorem cardinal (p : Bits) (I : Type) [Fintype I] :
    Fintype.card (Choices p I)=2^(header p * Fintype.card I) := by
  simp only [Choices,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_mul]

theorem coding_limit (F : Choices p I → Bits)
    (fee : ∀ v, (F v).length≤p.length^3) (one : Function.Injective F) :
    header p * Fintype.card I≤stride p := by
  let code (v) := Feedback.Native.take (stride p) (pad p (F v))
  have read (v) : pairFst (Feedback.Native.word (code v))=F v := by
    rw [show Feedback.Native.word (code v)=pad p (F v) from
      Feedback.Native.raw (padded (fee v)),pad,pairFst_pair]
  have inj : Function.Injective code := by
    intro v w eq
    apply one
    rw [←read v,eq,read w]
  have size := Fintype.card_le_of_injective _ inj
  change Fintype.card (Choices p I)≤Fintype.card (Fin (stride p) → Bool) at size
  rw [cardinal,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size

theorem large {t K : ℕ} (wide : K≤p.length) (cap : p.length^3≤K*t^2) :
    stride p < header p * Fintype.card (Family t) := by
  rw [OriginCut.count,header,stride]
  have big := cap.trans (Nat.mul_le_mul_right (t^2) wide)
  have eq : 5*(2*p.length+3)*(t^2+1)=10*(p.length*t^2)+10*p.length+15*t^2+15 := by ring
  omega

theorem Variants.collision (v : Variants p g T) (big : stride p<header p*Fintype.card I)
    (F : Finset Bits → Bits) (fee : ∀ x, (F (v.board x)).length≤p.length^3) :
    ∃ x y, v.board x≠v.board y ∧ F (v.board x)=F (v.board y) := by
  by_contra! no
  have one : Function.Injective (fun x => F (v.board x)) :=
    fun x y eq => Classical.byContradiction fun ne => no x y (fun e => ne (v.unique e)) eq
  exact big.not_ge (coding_limit _ fee one)

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.variants
#print axioms CoastlineQ.Own.Cube.OriginCut.coding_limit
#print axioms CoastlineQ.Own.Cube.OriginCut.large
#print axioms CoastlineQ.Own.Cube.OriginCut.Variants.collision
