import OwnCubeContextUniform

/-! Two ways of pricing the diagonal. The stronger one asks for
the truth value of every old row. The weaker one only asks for the
old K15 word. On a single-fault input of a qualified page the
two prices have exactly the same feasibility threshold. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant
open Pinned (GoodAt)
open Saturation.Drop (Contract normal folded output cellwise ordinary words on_bad)
open FinalWeave.Kernel (Panel)
open scoped Classical
noncomputable section

variable {ι : Type} {f : Rule ι} {k l t : ℕ} {A : TM k} {P : Packet}
    {r : Bits} {D : RawCircuit} {q : Polynomial ℕ}

/-- Evaluate the same normal table on an arbitrary predicate.
Equality with the original gate for a real encoded predicate is
proved below, not assumed for an unencoded predicate. -/
def table (P : Packet) (H : BoolInv 2 P.D.toTM.Q) : Panel :=
  normal (decide (¬∀ z, GoodAt P H z))

theorem original (A : TM k) (l : ℕ) (contract : Contract q) (D : RawCircuit) :
    folded q (Shore.page A l) D.encode =
      table (Select.packet A l) (inv (Select.packet A l) D) := by
  have dom : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  have eq : Crossing.Full (Shore.page A l) D.encode ↔
      ∀ r, GoodAt (Select.packet A l) (inv (Select.packet A l) D) r := by
    constructor
    · intro proof r
      apply (Block.worker A l D r).mp
      by_cases len : r.length=Shore.width (Shore.page A l)
      · exact proof.2 _ len
      exact contract.off _ _ _ dom len
    exact fun good => ⟨dom,fun z _ => (Block.worker A l D _).mpr (good z)⟩
  rw [cellwise contract,table,propext eq]

def SameWord (p : Bits) (q : Polynomial ℕ) (P : Packet) (f : Rule ι) (D : RawCircuit) :=
  ∃ c : Bits, c.length≤p.length^3 ∧ output (folded q p c) = output (table P (diagonal P f D))

def SameRows (p : Bits) (P : Packet) (f : Rule ι) (D : RawCircuit) :=
  ∀ z, demand p D.encode z ↔ GoodAt P (diagonal P f D) z

theorem unaltered (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (one : Fault (Shore.page A l) D.encode r)
    (formed : D.WellFormed (width (Select.packet A l).w)) :
    SameRows (Shore.page A l) (Select.packet A l) f D ↔ ¬Passes (Select.packet A l) f D := by
  have legal := fun z (yes : demand (Shore.page A l) D.encode z) =>
    law (fun _ => D) (fun _ => ⟨formed,one.1⟩) z
      (fun _ => (Block.worker A l D z).mp yes)
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  constructor
  · exact fun rows all => ((one.2.2 r one.2.1).mpr rfl) ((rows _).mpr (all r))
  intro fails z
  refine ⟨legal z,fun hit => ?_⟩
  by_contra miss
  have eq : z=r := Classical.byContradiction (fun ne => miss ((one.pass valid z).mpr ne))
  subst z
  apply fails
  intro w
  by_cases e : w=r
  · exact e.symm ▸ hit
  exact legal w ((one.pass valid w).mpr e)

theorem word_iff (own : Shore.real A l) (contract : Contract q)
    (one : Fault (Shore.page A l) D.encode r) :
    SameWord (Shore.page A l) q (Select.packet A l) f D ↔ ¬Passes (Select.packet A l) f D := by
  let P := Select.packet A l
  constructor
  · rintro ⟨c,fee,eq⟩ all
    have accept : table P (diagonal P f D)=normal false :=
      congrArg normal (decide_eq_false (not_not.mpr all))
    rw [accept,words.1,on_bad contract (Shore.no own) fee] at eq
    exact Saturation.Drop.nonunit eq
  intro rejected
  have fail : table P (diagonal P f D)=normal true :=
    congrArg normal (decide_eq_true rejected)
  exact ⟨D.encode,one.1,by rw [fail,on_bad contract (Shore.no own) one.1]⟩

theorem exact_bit (own : Shore.real A l) (contract : Contract q)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (actual : Bare.RealAt A l t r) (one : Fault (Shore.page A l) D.encode r)
    (formed : D.WellFormed (width (Select.packet A l).w)) :
    let p := Shore.page A l
    let P := Select.packet A l
    (SameRows p P f D ↔ SameWord p q P f D) ∧
    (SameWord p q P f D ↔ ¬Positive P f r) ∧
    (Positive P f r →
      output (table P (diagonal P f D))=1 ∧
      ∀ c : Bits, c.length≤p.length^3 → output (folded q p c)=0xd93) := by
  refine ⟨(unaltered law one formed).trans (word_iff own contract one).symm,
    (word_iff own contract one).trans (not_congr (rise law actual one formed)),fun hit => ?_⟩
  have yes := (rise law actual one formed).mpr hit
  exact ⟨(congrArg output (congrArg normal (decide_eq_false (not_not.mpr yes)))).trans words.1,
    fun c fee => (congrArg output (on_bad contract (Shore.no own) fee)).trans words.2⟩

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.original
#print axioms CoastlineQ.Own.Cube.Context.exact_bit
