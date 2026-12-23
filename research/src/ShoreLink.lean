import ShoreEnd
import ShoreHomology

/-! Literal own-packet checks and the full-board topological
experiment. On a correct own run every short candidate has the
same direction of the two *different* readings. On an arbitrary
packet they are logical complements, not two simultaneous costs. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}
open PNPBlueprint.FixedAlternation
open Coast (Contract Request Linked)
open CoastlineQ (Original)
variable {A : TM j} {pad : ℕ} {p : Bits} {R : Bits → Bits}

open Overall (compress)
open Overall.Fold.Leaf (decision)
open Overall.Cap (hardSpace)
open Elevator.Third.Tail (cheap base other)
open Coast (witnessBoard sheet)
def Reading (f : Bits → Bits) (p c : Bits) (M : TM k) :=
  let V := CoastlineQ.panel f p c
  let X := witnessBoard f p c false
  let Y := witnessBoard f p c true
  (X∈decision M ↔ p∈dom ∧ Coast.Good body width p c) ∧
  (X∈decision M ↔ Elevator.Outside.mistake cheap (base V)) ∧
  (X∈decision M ↔ base V∈Elevator.Circuit.closed) ∧
  (X∈decision M ↔ X∉hardSpace) ∧ Y∈hardSpace ∧
  (∀ d, sheet f p c d∈SAT.ThreeSAT.language ∧ compress (sheet f p c d)=witnessBoard f p c d)

theorem same_source :
    ∃ f∈FP, (∀ d, (fun x => sheet f (pairFst x) (pairSnd x) d)∈FP) ∧
      ∀ k (M : TM k) p c, Reading f p c M := by
  obtain ⟨q,h⟩ := contract
  obtain ⟨f,g,u⟩ := CoastlineQ.reduce_bad _ (P_compl h.cheap) q
  refine ⟨f,g,fun d => (Coast.fast g d).1,fun k M p c => ?_⟩
  obtain ⟨a,b,v,t⟩ := Coast.crossover h u M p c
  have e := (CoastlineQ.exact_row u p c).2.2.2.2.1
  exact ⟨a,t,a.trans ((Coast.packet h p c).symm.trans e.symm),
    a.trans (not_not.symm.trans (not_congr b).symm),v,fun _ => Coast.origin _ _ _ _⟩

def FamilyRun (f : Bits → Bits) (p : Bits) (M : TM k) :=
  ∀ c : Bits, c.length≤p.length^3 →
    let x := witnessBoard f p c false
    let y := witnessBoard f p c true
    x∉decision M ∧ x∈hardSpace ∧ y∈hardSpace ∧
    base (CoastlineQ.panel f p c)∉Elevator.Circuit.closed

theorem no_cross {f : Bits → Bits} {M : TM k} (h : ∀ c, Reading f p c M) (v : p∉Q) :
    FamilyRun f p M := by
  intro c l
  obtain ⟨a,_,t,e,y,_⟩ := h c
  have u : witnessBoard f p c false∉decision M := fun q =>
    v ((original p).mpr ⟨(a.mp q).1,c,l,(a.mp q).2⟩)
  exact ⟨u,not_not.mp (mt e.mpr u),y,mt t.mpr u⟩

theorem genuine (r : real A pad) (n : 1024≤(page A pad).length) :
    let p := page A pad
    ∃ S, Obstruction p S ∧ H p S (S.card-2) ∧
    ∃ F : ↥S → Bits, Function.Injective F ∧
      ∀ j, (F j).length≤p.length^3 ∧ ∀ y∈S, rawTest p (F j) y=[true] ↔ y≠j.val := by
  obtain ⟨S,b⟩ := obstructed r n
  have l := b.size
  have v := Nat.le_sqrt.mpr (show 32*32≤(page A pad).length from n)
  have t : 1024*32 ≤ (page A pad).length*Nat.sqrt (page A pad).length := Nat.mul_le_mul n v
  unfold Coast.Native.limit at l
  exact ⟨S,b,class_of_minimal b (by omega),facets b⟩

theorem result (eq : P=NP) :
    ∃ f∈FP, ∃ R∈FP, Coast.uniformRow dom body width R ∧
      ∀ j a (A : TM j) U, A.DecidesInTime Q U → BigO U (·^a) →
      ∃ cutoff, ∀ pad≥cutoff,
        let p := page A pad
        real A pad ∧ p∉Q ∧ all_fit p ∧ escaped R p ∧
        (∃ S, Obstruction p S ∧ H p S (S.card-2)) ∧
        ∀ n (M : TM n), FamilyRun f p M := by
  obtain ⟨f,fp,_,h⟩ := same_source
  obtain ⟨_,_,R,r,u,a⟩ := reinforced eq
  refine ⟨f,fp,R,r,u,fun j e A U v b => ?_⟩
  obtain ⟨k,t⟩ := a j e A U v b
  refine ⟨k,fun pad w => ?_⟩
  obtain ⟨run,l,c,y,_,z⟩ := t pad w
  obtain ⟨S,m,g,_⟩ := genuine run l
  exact ⟨run,c,y,z,⟨S,m,g⟩,fun n M => no_cross (h n M _) c⟩
end
end KnotRoundTrip.Next.Shore
