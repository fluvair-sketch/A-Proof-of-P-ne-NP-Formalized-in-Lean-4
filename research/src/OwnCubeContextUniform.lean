import OwnCubeContextFront
import OwnSelectQuery
import CrossingActual

/-! A polynomial-time word-dependent rule can be perfectly
row-preserving and solve every row under the very same collapse
hypothesis. Even its restriction to repeated inputs has no
cubic-size realization. This uses the existing shortest full
code theorem, with its honest length bound. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant
open Pinned (GoodAt)
open Saturation.Drop (Contract folded output ordinary words on_bad on_good)
open scoped Classical
noncomputable section

variable {ι : Type} {k : ℕ} {A : TM k} {l : ℕ} {F : Bits → Bits}

def observes (F : Bits → Bits) (p w : Bits) := decide (¬Select.absent (F p) w)
def lift (F : Bits → Bits) (p : Bits) (ι : Type) : Rule ι := fun w _ => observes F p w

theorem reads (fast : F∈FP) : FPPred (fun z => observes F (pairFst z) (pairSnd z)=true) :=
  (Select.absent_fp (mem_FP_comp pairFst_mem_FP fast) pairSnd_mem_FP).not.of_iff
    (fun _ => decide_eq_true_iff.symm)

theorem actual {p : Bits} {C : RawCircuit} (eq : F p=C.encode) (w : Bits) :
    observes F p w=Binary.observe C w := by
  rw [observes,eq,Bool.eq_iff_iff,decide_eq_true_iff,Select.absent_iff]
  cases Binary.observe C w <;> decide

theorem representation (proof : Crossing.Full (Shore.page A l) (F (Shore.page A l))) :
    ∃ D : RawCircuit, F (Shore.page A l)=D.encode ∧
      ∀ r, GoodAt (Select.packet A l) (inv (Select.packet A l) D) r := by
  have every : ∀ r, Shore.rawTest (Shore.page A l) (F (Shore.page A l)) r=[true] := by
    obtain ⟨_,contract⟩ := Shore.contract
    intro r
    apply ((Shore.applies _ _ _).mp _).2
    by_cases atWidth : r.length=Shore.width (Shore.page A l)
    · exact proof.2 _ atWidth
    exact contract.off _ _ _ proof.1 atWidth
  obtain ⟨D,e⟩ := Select.extract A l _ (fun r _ _ => every r)
  rw [e] at every
  exact ⟨D,e,fun r => (Block.worker A l _ _).mp
    ((Migrate.demand_iff A l D r).mpr (every r))⟩

def Expensive (P : Packet) (n : ℕ) (f : Rule ι) :=
  Reliable P n f ∧ (∀ C : ι → RawCircuit, ∀ r, GoodAt P (mix P f C) r) ∧
    ∀ D, Passes P f D ∧ ¬Cheap P n f D

theorem retains (own : Shore.real A l) (proof : Crossing.Full (Shore.page A l) (F (Shore.page A l)))
    (ι : Type) :
    Expensive (Select.packet A l) (Shore.page A l).length (lift F (Shore.page A l) ι) := by
  let p := Shore.page A l
  let P := Select.packet A l
  obtain ⟨D,e,works⟩ := representation proof
  have result (C : ι → RawCircuit) : mix P (lift F p ι) C=inv P D := by
    funext t m a v;exact actual e _
  have all (C : ι → RawCircuit) (r : Bits) : GoodAt P (mix P (lift F p ι) C) r :=
    (result C).symm ▸ works r
  exact ⟨fun C _ r _ => all C r,all,fun G =>
    ⟨all (fun _ => G),no_discount own (all (fun _ => G))⟩⟩

def Contrast (A : TM k) (F : Bits → Bits) (l : ℕ) :=
  let p := Shore.page A l
  let P := Select.packet A l
  Crossing.shortest p (F p) ∧ p.length^3<(F p).length ∧
  (∀ (ι : Type), Expensive P p.length (lift F p ι)) ∧
  ∀ q : Polynomial ℕ, Contract q →
    output (folded q p (F p))=1 ∧
    ∀ c : Bits, c.length≤p.length^3 → output (folded q p c)=0xd93

theorem contrast (own : Shore.real A l) (best : Crossing.shortest (Shore.page A l) (F (Shore.page A l))) :
    Contrast A F l := by
  have no := Shore.no own
  refine ⟨best,?_,retains own best.1,fun q h =>
    ⟨(ordinary h _ _).mpr best.1,fun c n => by rw [on_bad h no n,words.2]⟩⟩
  by_contra! short
  exact no ((Shore.original _).mpr ⟨best.1.1,_,short,best.1.2⟩)

theorem uniform (collapse : Complexity.P=Complexity.NP) (speed : fast A) :
    ∃ F∈FP, FPPred (fun z => observes F (pairFst z) (pairSnd z)=true) ∧
      ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
        Contrast A F x.val ∧ Crossing.ticket A F K (Shore.page A x.val) := by
  obtain ⟨_,_,run,bound⟩ := speed
  obtain ⟨F,K,N,fp,u,h⟩ := Crossing.reinforce collapse run bound
  exact ⟨F,fp,reads fp,K,N,u,fun x t =>
    ⟨contrast x.property (h x t).2.1,h x t⟩⟩

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.retains
#print axioms CoastlineQ.Own.Cube.Context.uniform
