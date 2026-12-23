import OwnCubeOriginBills

/-! Statement exposed on the original kernel. One same-depth
cohort has one current code and one finite report. The signed
continuations separate it. Every resulting two-bill history has
an exactly attained least total at the original diagonal price. -/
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

open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open Pairs (Input)
open Bundle (stride)
namespace IndexSAT
variable {p : Bits} {n K u : ℕ} {T : Finset Bits} {F : Bits → Bits} {s : Supply}
    {P : Pairs p n} {f : Slot (3*u) → Input n}

theorem changed (family : Cohort s P F T f) (i j : Slot (3*u)) (ne : i≠j) :
    report s P (f i) []=report s P (f j) [] ∧
    reply s P (f i) (check (f i))=true ∧ reply s P (f j) (check (f i))=false ∧
    report s P (f i) (check (f i))≠report s P (f j) (check (f i)) := by
  have yes := (diagonal P (f i) (f i) s).mpr rfl
  have no := Bool.eq_false_iff.mpr (mt (diagonal P (f j) (f i) s).mp
    (fun eq => ne (family.distinct eq.symm)))
  refine ⟨family.same i j,yes,no,fun eq => ?_⟩
  have hold : reply s P (f i) (check (f i))=reply s P (f j) (check (f i)) :=
    congrArg s.reader.decode eq
  exact Bool.false_ne_true (no.symm.trans (hold.symm.trans yes))

def Continue (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (extra : Slot (3*u) → Bits) :=
  ∃ next : List ℕ → Bits → Bits → Bool,
    ∀ i z, next (report s P (f i) []) (extra i) z=reply s P (f i) z

theorem distinguishes (family : Cohort s P F T f)
    {extra : Slot (3*u) → Bits} (ok : Continue s P f extra) : Function.Injective extra := by
  obtain ⟨read,all⟩ := ok
  intro i j same
  by_contra ne
  obtain ⟨past,yes,no,_⟩ := changed family i j ne
  have after := all i (check (f i))
  rw [past,same,all,yes,no] at after
  exact Bool.false_ne_true after

theorem no_extra (family : Cohort s P F T f) (big : stride p<3*u)
    {extra : Slot (3*u) → Bits} (cap : ∀ i, (extra i).length≤p.length^3) :
    ¬Continue s P f extra := by
  intro go
  have size : Fintype.card (Input (3*u))=Fintype.card (Slot (3*u)) := by
    simp [Input,Slot]
  let e := Fintype.equivOfCardEq size
  exact Pairs.bounded (p:=p) (view:=extra ∘ e) (fun i => cap _) big
    ((distinguishes family go).comp e.injective)

structure Law (s : Supply) (P : Pairs p n) (F : Bits → Bits) (T : Finset Bits)
    (f : Slot (3*u) → Input n) : Prop where
  family : Cohort s P F T f
  sat : (formula P).Is3CNF ∧ (formula P).length=2*n+1
  equal : matrix s P f=PNP.KernelTensor.matrix s.middle u
  read : ∀ i r, reply s P (f i) (probe r)=f i r
  origin : (paid s P f 0).card=1
  endAt : (paid s P f (n+n)).card=2^(3*u)
  grow : ∀ k l, k≤l → paid s P f k⊆paid s P f l
  actual : ∀ k, ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=history s P f k ∧
    (∀ q, w.precise q) ∧
    (∀ q, w.first.price q=q*(fixup s P f k).card) ∧
    (∀ q, w.second.price q=q*(paid s P f k).card) ∧
    ∀ q, w.charge q=q*2^(3*u)
  optimal : ∀ k q : ℕ, 4*(3*u)≤q →
    IsLeast {v : ℕ | ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=history s P f k ∧ w.precise q ∧ w.charge q=v} (q*2^(3*u))

theorem law (family : Cohort s P F T f) (pos : 0<u) :
    Law s P F T f :=
  ⟨family,syntax_ok P,matrix_eq family.distinct,fun _ r => one P _ r s,
    initial_count s P f,end_count s P f family.distinct,fun _ _ a => growing s P f a,
    bills s P f,minimal s P f pos⟩

theorem build (s : Supply) (core : Core p T) (pick : Feedback.Native.chooses F)
    (P : Pairs p n) (rates : Rates p K n)
    {A : List (List ℕ)}
    (legal : ∀ u v, PNP.TriangleSimulation.signature s.reader.level (pair u v)∈A)
    (pos : 0<u) (cap : A.toFinset.card+3*u≤n/2-stride p) :
    ∃ f : Slot (3*u) → Input n, Law s P F T f := by
  obtain ⟨f,history⟩ := cohort s core pick P rates legal cap
  exact ⟨f,law history pos⟩
end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.changed
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.no_extra
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.build
