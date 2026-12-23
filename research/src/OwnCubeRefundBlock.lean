import OwnCubeRefundSeed

/-! Find a short consecutive block of actual bit tests inside a
large set of prefixes. No assumption about independence of tests
is used. If every block had too few distinct projections, their
combined messages would encode the original injective family in
fewer bits. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

namespace Block
variable {n E m a : ℕ}

def chunks (n m : ℕ) := n/m+1

def site (positive : 0<n) (j : Fin (chunks n m)) (b : Fin m) : Fin n :=
  ⟨min (j.val*m+b.val) (n-1),by omega⟩

theorem hit (positive : 0<n) (wide : 0<m) (i : Fin n) :
    ∃ j b, site (m:=m) positive j b=i := by
  let j : Fin (chunks n m) := ⟨i.val/m,Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  let b : Fin m := ⟨i.val%m,Nat.mod_lt _ wide⟩
  refine ⟨j,b,Fin.ext ?_⟩
  have eq : i.val/m*m+i.val%m=i.val := by
    rw [Nat.mul_comm,Nat.div_add_mod]
  change min (i.val/m*m+i.val%m) (n-1)=i.val
  rw [eq,min_eq_left (by omega)]

def restrict (positive : 0<n) (f : Slot a → Input n)
    (j : Fin (chunks n m)) (r : Slot a) (b : Fin m) := f r (site positive j b)

theorem find (positive : 0<n) (wide : 0<m) (f : Slot a → Input n)
    (many : Function.Injective f) (high : E*chunks n m<a) :
    ∃ (j : Fin (chunks n m)) (e : Slot E → Slot a),
      Function.Injective (fun r => restrict positive f j (e r)) := by
  let F := fun j : Fin (chunks n m) => restrict positive f j
  let S (j) := Finset.univ.image (F j)
  have reach : ∃ j, 2^E≤(S j).card := by
    by_contra! small
    have fits (j) : Nonempty (↥(S j) ↪ Slot E) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_coe,Fintype.card_fin]
      exact (small j).le
    let key := fun j => Classical.choice (fits j)
    let compress (r : Slot a) (j : Fin (chunks n m)) :=
      key j ⟨F j r,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have inj : Function.Injective compress := by
      intro r s same
      apply many
      funext i
      obtain ⟨j,b,rfl⟩ := hit positive wide i
      have eq : F j r=F j s := congrArg Subtype.val ((key j).injective (congrFun same j))
      exact congrFun eq b
    have count := Fintype.card_le_of_injective _ inj
    change Fintype.card (Slot a)≤Fintype.card (Fin (chunks n m) → Slot E) at count
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,←pow_mul] at count
    exact high.not_ge ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp count)
  obtain ⟨j,room⟩ := reach
  have space : Fintype.card (Slot E)≤Fintype.card ↥(S j) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact room
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le space
  have represented (i) : ∃ s, F j s=(tag i).val := by
    obtain ⟨s,_,eq⟩ := Finset.mem_image.mp (tag i).property
    exact ⟨s,eq⟩
  choose e h using represented
  refine ⟨j,e,fun r s agree => tag.injective (Subtype.ext ?_)⟩
  exact (h r).symm.trans (agree.trans (h s))

def depth (n E : ℕ) := n/4+E+1

theorem enough (n E : ℕ) : E*chunks n (4*E)<depth n E := by
  have low : E*(n/(4*E))≤n/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    have z := Nat.div_mul_le_self n (4*E)
    exact le_trans (le_of_eq (by ring : E*(n/(4*E))*4=n/(4*E)*(4*E))) z
  rw [chunks,Nat.mul_add,Nat.mul_one,depth]
  omega

theorem cheap (big : 6≤E) : 1+2*(4*E)<2^E := by
  induction E,big using Nat.le_induction with
  | base => decide
  | succ e h ih =>
    rw [pow_succ]
    omega

end Block

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Block.hit
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Block.find
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Block.enough
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Block.cheap
