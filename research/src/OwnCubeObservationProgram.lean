import OwnCubeObservationAxes

/-! The formal separation of choices is not confined to a
noncomputable decoder. On the explicit selected list, the original
fixed FP writer supplies ONE paid code for every proper observation.
It can be copied into all slots of the indicated rule. No hidden
list is supplied with the ordinary input of Q. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section

variable {j E l n : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} {s : Record q A l b} {e : Corner ↪ Slot E} {f : Rule s.Early}
    {T U : Finset W}

def supplied (m : Machines) (p : W) (S : Finset W) : Corner → W :=
  fun _ => m.D.fn (pack p S.toList)

theorem writer (out : Output m q (Shore.page A l) n T)
    (all : Expensive (Select.packet A l) (Shore.page A l).length f)
    (bound : Boundary s e f n T) (sub : U⊆unseen b e T) :
    let p := Shore.page A l
    let S := visible b e ∪ U
    (pack p S.toList).length=2*p.length+4+(Shore.width p+2)*(8+U.card) ∧
    (supplied m p S∈free s e f U ↔ U ≠ unseen b e T) := by
  let p := Shore.page A l
  let S := visible b e ∪ U
  have part : S⊆T := Finset.union_subset (belongs s e out.final.core)
    (sub.trans Finset.sdiff_subset)
  have typed : widthOK p S.toList := fun z h => out.final.core.typed z (part (Finset.mem_toList.mp h))
  have diff : Disjoint (visible b e) U := Finset.disjoint_left.mpr
    (fun _ a m => (Finset.mem_sdiff.mp (sub m)).2 a)
  have sz : S.toList.length=8+U.card := by
    rw [Finset.length_toList,Finset.card_union_of_disjoint diff,eight]
  refine ⟨(Inspect.size typed).trans (by rw [sz]),?_,?_⟩
  · intro ok same
    obtain ⟨r,mem,miss⟩ := (bound.possible U sub).mp ⟨_,ok⟩
    exact miss (same.symm ▸ mem)
  intro notAll
  have gap : ¬unseen b e T⊆U := fun back => notAll (Finset.Subset.antisymm sub back)
  obtain ⟨r,mem,notU⟩ := Finset.not_subset.mp gap
  have proper : S ⊂ T := ⟨part,fun h =>
    (Finset.mem_union.mp (h (Finset.mem_sdiff.mp mem).1)).elim
      (Finset.mem_sdiff.mp mem).2 notU⟩
  let c := Feedback.Native.print m.D.fn p S.toList
  have pass : agrees p c S.toList := m.chooses p S.toList typed (out.final.core.face S proper)
  have yes (z) (hit : z∈S) := pass.2 z (Finset.mem_toList.mpr hit)
  refine ⟨fun i k => ?_,fun i => ⟨pass.1,fun z m => ?_⟩⟩
  · rw [Plate.result,decide_eq_true_iff]
    exact iff_of_true (yes _ (Finset.mem_union_left _ (visible_at e k))) ((all.2.2 _).1 _)
  exact iff_of_true (yes _ (Finset.mem_union_right _ m)) ((all.2.2 _).1 _)

variable {a : Supply} {u K : ℕ} {G : W → W} {x : Qualified m.A}
    {b : Board (3*u)} {y : W} {s : Record q m.A x.val b}
    {e : Corner ↪ Slot (3*u)} {d : Dialogue Bool (2^(3*u)-1) 0}

theorem actual (g : Aligned a m q G K u x b y n T s e d)
    (big : 4096≤(Shore.page m.A x.val).length) :
    let p := Shore.page m.A x.val
    let P := Select.packet m.A x.val
    let F := Context.lift G p s.Early
    let H := unseen b e T
    m.D.fn∈FP ∧ Reliable P p.length F ∧ Solves P T F s.earlier ∧
    Boundary s e F n T ∧
    (∀ U⊆H, let S := visible b e ∪ U
      (pack p S.toList).length=2*p.length+4+(Shore.width p+2)*(8+U.card) ∧
      (supplied m p S∈free s e F U ↔ U≠H)) ∧
    ¬Common s e F T := by
  have rule := g.stage.reference.1.2.2.1 s.Early
  have hold := rule.2.1 s.earlier
  have limit := boundary s e x.property big g.latest g.stage.trail _ rule.1
    (fun i => hold _)
  have fp : m.D.fn∈FP := ⟨m.D.power,m.D.k,m.D.M,m.D.time,m.D.run,m.D.poly⟩
  exact ⟨fp,rule.1,fun z _ => hold z,limit,fun _ sub =>
    writer g.stage.trail rule limit sub,limit.no_common⟩

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.writer
#print axioms CoastlineQ.Own.Cube.Observation.actual
