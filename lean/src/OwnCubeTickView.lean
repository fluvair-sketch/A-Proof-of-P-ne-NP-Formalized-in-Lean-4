import OwnCubeThreeTicks

/-! An unconditional comparison using the real checker. The sampled
clocks, cross-table and all three projected K15 blocks coincide.
Changing one physical free bit of the packet changes whether both
requirements can hold together. The packet and the circuit strings
themselves are not part of this reduced observation. -/
namespace CoastlineQ.Own.Cube.Ticks
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant
open Saturation.Drop (Contract)
open FinalWeave.Kernel (Panel)
open scoped Classical
noncomputable section

variable {k i j : ℕ} {A : TM k} {q : Polynomial ℕ}

namespace Sample
abbrev Id := Option Bool

def code (s : Sample A i) : Id → RawCircuit
  | none => s.D
  | some b => s.C b

def test (s : Sample A i) : Id → Bits
  | none => s.final
  | some b => s.line b

def clock (_s : Sample A i) : Id → ℕ
  | none => endAt A i
  | some b => time A i b

theorem event (s : Sample A i) (j : Id) : Level.Event A i (s.clock j) (s.test j) (s.code j) := by
  cases j with
  | none => exact ⟨s.data.later,s.data.last,s.data.formed⟩
  | some b => exact ⟨s.data.events b,s.data.one b,(s.data.paid b).1⟩

theorem test_inj (s : Sample A i) : Function.Injective s.test := by
  have miss : ¬demand (Shore.page A i) s.D.encode s.final :=
    (s.data.last.2.2 s.final s.data.last.2.1).mpr rfl
  have diff (b) : s.final≠s.line b := fun e => miss (e.symm ▸ s.data.feasible.2 b)
  intro a b e
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;>
    first | rfl | exact (diff _ e).elim | exact (diff _ e.symm).elim |
      exact (s.different e).elim | exact (s.different e.symm).elim

theorem matrix (s : Sample A i) (a b : Id) :
    demand (Shore.page A i) (s.code a).encode (s.test b) ↔ b≠a := by
  have v : Shore.page A i∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A i
  rw [(s.event a).fault.pass v,ne_eq,s.test_inj.eq_iff]

theorem prices (s : Sample A i) (a : Id) :
    (s.code a).encode.length=s.D.encode.length ∧
      (s.code a).encode.length≤(Shore.page A i).length^3 :=
  ⟨by cases a with
      | none => rfl
      | some b => obtain ⟨_,h⟩ := s.near b;exact h.1,(s.event a).fault.1⟩

abbrev View := ℕ × ℕ × (Id → ℕ) × (Id → Id → Bool) × (Id → Panel)
def see (s : Sample A i) (q : Polynomial ℕ) : View :=
  let p := Shore.page A i
  (p.length,Shore.width p,s.clock,fun a b => decide (demand p (s.code a).encode (s.test b)),
    fun a => Saturation.Drop.folded q p (s.code a).encode)

def Can (s : Sample A i) (q : Polynomial ℕ) :=
  Context.EarlyFace (Shore.page A i) (Select.packet A i) q s.line s.C s.D

theorem summary (s : Sample A i) (contract : Contract q) :
    s.see q=((Shore.page A i).length,Shore.width (Shore.page A i),s.clock,
      (fun a b => decide (b≠a)),fun _ => Saturation.Drop.normal true) := by
  dsimp only [see]
  have matrix' : (fun a b => decide (demand (Shore.page A i) (s.code a).encode (s.test b)))=
      (fun a b => decide (b≠a)) := by
    funext a b; exact decide_eq_decide.mpr (s.matrix a b)
  have gate : (fun a => Saturation.Drop.folded q (Shore.page A i) (s.code a).encode) =
      (fun _ => Saturation.Drop.normal true) :=
    funext fun a => (public_word contract (s.event a).fault).1
  rw [matrix',gate]

theorem same (s : Sample A i) (d : Sample A j) (contract : Contract q)
    (len : Migrate.Same A i j) : s.see q=d.see q := by
  obtain ⟨u,v⟩ := same_clock A len
  have eq : s.clock=d.clock := by funext a;cases a;exact v;exact congrFun u _
  rw [s.summary contract,d.summary contract,len,(Migrate.fields A len).2.2,eq]
end Sample

def Comparable (q : Polynomial ℕ) (n i : ℕ) :=
  let p := Shore.page Twins.source i
  let v := Shore.page Twins.source (i+1)
  p.length=n ∧ v.length=n ∧ Needle.Flip p v (Twins.location Twins.source 0) ∧
  ¬Shore.real Twins.source i ∧ ¬Shore.real Twins.source (i+1) ∧
  p∈Shore.Q ∧ v∉Shore.Q ∧ ∃ (s : Sample Twins.source i) (d : Sample Twins.source (i+1)),
    s.see q=d.see q ∧ s.Can q ∧ ¬d.Can q

theorem begins (i : ℕ) : Starts Twins.source i := by
  obtain ⟨_,path,_⟩ := Twins.run (Shore.page Twins.source i)
  obtain ⟨v,p,_⟩ := TM.reachesIn_prefix_internal path (Nat.le_add_left 2 _)
  exact ⟨v,p⟩

theorem matched (contract : Contract q) (H : ℕ) :
    ∃ N, ∀ n≥N, ∃ i≥H, Comparable q n i := by
  obtain ⟨L,sample⟩ := make Twins.source
  obtain ⟨M,find⟩ := Twins.twins H
  refine ⟨max L M,fun n high => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp high
  obtain ⟨i,t,left,right,flip,yes,_,no,u,v⟩ := find n b
  obtain ⟨s⟩ := sample i (a.trans_eq left.symm) (begins i)
  obtain ⟨d⟩ := sample (i+1) (a.trans_eq right.symm) (begins _)
  exact ⟨i,t,left,right,flip,u,v,yes,no,s,d,s.same d contract (left.trans right.symm),
    (s.data.iff contract).mpr yes,mt (d.data.iff contract).mp no⟩

theorem insufficient (contract : Contract q) (H : ℕ) :
    ∃ N, ∀ n≥N, ¬∃ decideBoth : Sample.View → Prop,
      ∀ i≥H, (Shore.page Twins.source i).length=n →
        ∀ s : Sample Twins.source i, decideBoth (s.see q) ↔ s.Can q := by
  obtain ⟨N,find⟩ := matched contract H
  refine ⟨N,fun n h => ?_⟩
  rintro ⟨D,test⟩
  obtain ⟨i,large,left,right,_,_,_,_,_,s,d,eq,ok,bad⟩ := find n h
  have p := (test i large left s).mpr ok
  rw [eq] at p
  exact bad ((test _ (large.trans (Nat.le_succ _)) right d).mp p)

end
end CoastlineQ.Own.Cube.Ticks
#print axioms CoastlineQ.Own.Cube.Ticks.Sample.prices
#print axioms CoastlineQ.Own.Cube.Ticks.matched
#print axioms CoastlineQ.Own.Cube.Ticks.insufficient
