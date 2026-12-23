import OwnCubePressSignal

/-! Exact extra message capacity when the entire binary record
for the requested column is free. One additional bit suffices
when the column is known first. The reverse order requires at
least E minus the binary logarithm of the actual input size. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared.Binary
variable {E b : ℕ}

def base (E : ℕ) : Input E := fun _ => false
abbrev Fibre (E : ℕ) := {x : Input E // codeword x=codeword (base E)}

def reference (x : Input E) := Function.invFun codeword (codeword x)

theorem reference_ok (x : Input E) : codeword (reference x)=codeword x :=
  Function.invFun_eq ⟨x,rfl⟩

def relative (x : Input E) : Fibre E :=
  ⟨change (base E) (reference x) x, (bits (reference_ok x) (base E)).symm⟩

theorem recover {x y : Input E} (r : record x=record y)
    (eq : relative x=relative y) : x=y := by
  have same : reference x=reference y := congrArg (Function.invFun codeword) (read_iff.mp r)
  have agree := congrArg Subtype.val eq
  change change (base E) (reference x) x=change (base E) (reference y) y at agree
  rw [same] at agree
  exact add_injective _ _ agree

def Before (E b : ℕ) :=
  ∃ tag : Input E → Input b, ∃ f : Input b → Input E → (Probe₂ → ℕ) → Bool,
    ∀ x j, f (tag x) j (record x j)=true ↔ code x j∈SAT.language
def After (E b : ℕ) :=
  ∀ j : Input E, ∃ tag : Input E → Input b, ∃ f : Input b → (Probe₂ → ℕ) → Bool,
    ∀ x, f (tag x) (record x j)=true ↔ code x j∈SAT.language

theorem precise : Before E b ↔ Fintype.card (Fibre E)≤2^b := by
  have cap : Fintype.card (Input b)=2^b := by simp [Input]
  rw [←cap]
  constructor
  · rintro ⟨tag,f,ok⟩
    apply Fintype.card_le_of_injective (fun x : Fibre E => tag x.1)
    intro x y same
    have eq := read_iff.mpr (x.2.trans y.2.symm)
    have yes := (ok x.1 x.1).mpr ((truth ..).mpr rfl)
    change tag x.val=tag y.val at same
    rw [same,eq] at yes
    exact Subtype.ext ((truth ..).mp ((ok y.1 x.1).mp yes)).symm
  intro h
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le h
  let tag := fun x : Input E => index (relative x)
  refine ⟨tag,fun name j obs => decide (name=tag j ∧ obs=record j j),fun x j => ?_⟩
  rw [decide_eq_true_iff,truth]
  exact ⟨fun t => recover ((any_column j).mp t.2) (index.injective t.1),by rintro rfl;exact ⟨rfl,rfl⟩⟩

theorem size_fibre (big : 22≤E) :
    2^(slack E)≤Fintype.card (Fibre E) ∧ Fintype.card (Fibre E)≤2^E := by
  obtain ⟨F,inj,all⟩ := group big
  let v := F (Refund.root _)
  let tag (i : Slot (slack E)) : Fibre E :=
    ⟨change (base E) v (F i),(bits (all (Refund.root _) i) (base E)).symm⟩
  have distinct : Function.Injective tag := by
    intro i j eq
    exact inj (add_injective (base E) v (congrArg Subtype.val eq))
  have low := Fintype.card_le_of_injective _ distinct
  have hi := Fintype.card_le_of_injective (fun x : Fibre E => x.val) Subtype.val_injective
  simpa only [Fintype.card_fin,Input,Fintype.card_fun,Fintype.card_bool] using And.intro low hi

theorem price (big : 22≤E) :
    (After E b ↔ 1≤b) ∧ (Before E b ↔ Fintype.card (Fibre E)≤2^b) ∧
    (Before E b → E-(totalSize E).log2≤b) ∧ Before E E := by
  refine ⟨⟨?_,?_⟩,precise,fun yes => ?_,precise.mpr (size_fibre big).2⟩
  · intro all
    by_contra! low
    let j := base E
    obtain ⟨y,ne,agreement,yes,no⟩ := off_diagonal big j
    obtain ⟨tag,f,works⟩ := all j
    have eq : tag j=tag y := by funext i;exact False.elim (by have := i.isLt;omega)
    have obs : record j j=record y j := funext fun c =>
      agreement j c.val c.property.1 c.property.2.1 c.property.2.2
    have h := (works j).mpr yes
    rw [eq,obs] at h
    exact no ((works y).mp h)
  · intro nonempty j
    refine ⟨fun x _ => decide (x=j),fun t _ => t ⟨0,nonempty⟩,fun x => ?_⟩
    exact decide_eq_true_iff.trans (truth x j).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((size_fibre big).1.trans (precise.mp yes))
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.recover
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.precise
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.size_fibre
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.price
