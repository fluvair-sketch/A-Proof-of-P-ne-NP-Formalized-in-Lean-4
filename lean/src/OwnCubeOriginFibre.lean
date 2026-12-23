import OwnCubeOriginTrade

/-! One fibre of equal, correct current answers. Every two
members have a common continuation with disjoint legal outputs.
At the first suffix read, either their memories are all distinct
or some two must return to read a differing prefix bit. -/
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

open Feedback.Native (chooses)
open Bundle (pad padded stride)
namespace Pairs
variable {p : Bits} {n k r : ℕ} {T : Finset Bits} {F : Bits → Bits}
    {M : TM k} {U : ℕ → ℕ} (P : Pairs p n)

def Uniform (P : Pairs p n) (F : Bits → Bits) (T : Finset Bits)
    (S : Finset (Input n)) (c : Bits) :=
  (∀ x∈S, P.now F x=c ∧ c∈cover p (P.first x).toFinset) ∧
  ∀ x∈S, ∀ y∈S, x≠y → ∃ i,
    x i≠y i ∧ Disjoint (cover p (P.full x i T).toFinset) (cover p (P.full y i T).toFinset) ∧
      P.later F T x i≠P.later F T y i

def SameTail (S : Finset (Input n)) (r : ℕ) :=
  ∀ x∈S, ∃ v : Input r, extend n v=x

private theorem populous {α β : Type} [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β]
    (f : α → β) {h : ℕ} (le : Fintype.card β*h≤Fintype.card α) :
    ∃ y, h≤(Finset.univ.filter (fun x => f x=y)).card := by
  let Y := (Finset.univ : Finset β)
  let G (y : β) := Finset.univ.filter (fun x => f x=y)
  obtain ⟨y,_,best⟩ := Finset.exists_max_image Y (fun y => (G y).card) Finset.univ_nonempty
  have sub : Finset.univ ⊆ Y.biUnion G := fun x m =>
    Finset.mem_biUnion.mpr ⟨f x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨m,rfl⟩⟩
  have total := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum best))
  simp only [Y,Finset.card_univ,Finset.sum_const,smul_eq_mul] at total
  exact ⟨y,Nat.le_of_mul_le_mul_left (le.trans total) Fintype.card_pos⟩

theorem fibre (core : Core p T) (choice : chooses F) (enough : stride p≤r) (le : r≤n) :
    ∃ S : Finset (Input n), ∃ c, 2^(r-stride p)≤S.card ∧
      Uniform P F T S c ∧ SameTail S r := by
  let i₀ : Fin n := ⟨0,by unfold stride at enough;omega⟩
  let ans (x : Input r) := P.now F (extend n x)
  let tag : Input r → Fin (stride p) → Bool :=
    fun x => Feedback.Native.take (stride p) (pad p (ans x))
  have read (x) : pairFst (Feedback.Native.word (tag x))=ans x := by
    have fee := (P.on_input (extend n x) core choice i₀).1
    rw [show Feedback.Native.word (tag x)=pad p (ans x) from
      Feedback.Native.raw (padded fee),pad,pairFst_pair]
  have bound : Fintype.card (Fin (stride p) → Bool)*2^(r-stride p)≤Fintype.card (Input r) := by
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←pow_add,
      Nat.add_sub_of_le enough]
    exact le_rfl
  obtain ⟨w,high⟩ := populous tag bound
  let X := Finset.univ.filter fun x => tag x=w
  let S := X.image (extend n)
  let c := pairFst (Feedback.Native.word w)
  refine ⟨S,c,?_,⟨?_,?_⟩,?_⟩
  · unfold S
    rw [Finset.card_image_of_injective _ (extend_inj le)]
    exact high
  · intro x m
    obtain ⟨y,mem,rfl⟩ := Finset.mem_image.mp m
    have eq : P.now F (extend n y)=c:= (read y).symm.trans
      (congrArg (fun b => pairFst (Feedback.Native.word b)) (Finset.mem_filter.mp mem).2)
    exact ⟨eq,eq ▸ (show P.now F (extend n y)∈cover p (P.first (extend n y)).toFinset from
      P.on_input _ core choice i₀)⟩
  · intro x _ y _ ne
    obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
    exact ⟨i,diff,P.incompatible x y i core diff,P.later_input x y i core choice diff⟩
  intro x m
  obtain ⟨y,_,hit⟩ := Finset.mem_image.mp m
  exact ⟨y,hit⟩

variable {P : Pairs p n} (C : Cut P T M)

def CrossedBack (C : Cut P T M) (F : Bits → Bits) (S : Finset (Input n)) (r : ℕ) :=
  ∃ x∈S, ∃ y∈S, ∃ i, x i≠y i ∧ C.record x=C.record y ∧ P.now F x=P.now F y ∧
    P.later F T x i≠P.later F T y i ∧ Revisit C x y i r

theorem Cut.two_ways (core : Core p T) (choice : chooses F) (run : M.ComputesInTime F U)
    (enough : stride p≤r) (le : r≤n) :
    ∃ S : Finset (Input n), ∃ c, 2^(r-stride p)≤S.card ∧
      Uniform P F T S c ∧ SameTail S r ∧
        (Set.InjOn C.record ↑S ∨ CrossedBack C F S r) := by
  obtain ⟨S,c,bound,same,tails⟩ := P.fibre core choice enough le
  refine ⟨S,c,bound,same,tails,?_⟩
  by_cases inj : Set.InjOn C.record ↑S
  · exact .inl inj
  refine .inr ?_
  unfold Set.InjOn at inj
  push Not at inj
  obtain ⟨x,inX,y,inY,memory,ne⟩ := inj
  obtain ⟨i,bit,_,later⟩ := same.2 x inX y inY ne
  refine ⟨x,inX,y,inY,i,bit,memory,((same.1 x inX).1.trans (same.1 y inY).1.symm),
    later,C.return_at x y i core choice run memory bit ?_⟩
  obtain ⟨a,rfl⟩ := tails x inX
  obtain ⟨b,rfl⟩ := tails y inY
  exact P.early_bit core le a b i

theorem CrossedBack.price {S : Finset (Input n)} (h : CrossedBack C F S r) (le : r≤n) :
    ∃ x∈S, ∃ i d l, (n-r)*Shore.width p<d ∧ l<bodyStart n T+r*Shore.width p ∧
      Read M p (P.data x i T) (C.clock x+d) l := by
  obtain ⟨x,inX,_,_,i,_,_,_,_,d,l,_,_,early,_,cost,real,_⟩ := h
  refine ⟨x,inX,i,d,l,?_,early,real⟩
  have sum : (n-r)*Shore.width p+r*Shore.width p=n*Shore.width p := by
    rw [←Nat.add_mul,Nat.sub_add_cancel le]
  unfold border at cost
  omega
end Pairs

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.fibre
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.Cut.two_ways
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.CrossedBack.price
