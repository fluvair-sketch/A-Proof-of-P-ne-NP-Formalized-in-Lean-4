import OwnCubeLastFace

/-! There are two different quantities. One extra bit is needed
by a saturated dialogue on its finite input family. The least
number of hidden row exceptions needed to realize the activated
archive predicates is also one. Each is proved in its own model. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} {y : W} {T : Finset W}
    (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)

local notation "o" => Weave.OddCube.origin

def Tolerates (T : Finset W) (d : ℕ) :=
  ∃ S : Finset W, S⊆T ∧ S.card≤d ∧ hidden b e S ∧ Recover s e f S

theorem recenter (same : b.page=Shore.page A l) (side : Middle b y)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (core : Core (Shore.page A l) T) :
    let L := route s e f b.base
    y∈T ∧ hidden b e {y} ∧ Replays s e f {y} L ∧ GridFits s e f L ∧
    ∀ i, (Passes (Select.packet A l) f (s.code (e i)) →
      L i=b.base ∧ Fault (Shore.page A l) (L i) y) ∧
      (¬Passes (Select.packet A l) f (s.code (e i)) →
      L i=(s.code (e i)).encode ∧ Fault (Shore.page A l) (L i) (b.row (e i))) := by
  have charge : Fault (Shore.page A l) b.base y := same ▸ side.extra
  have off : hidden b e {y} := fun i z => side.outside _ (Finset.mem_singleton.mp z)
  have ok : Outside (Shore.page A l) b.base {y} := by
    have valid : Shore.page A l∈Shore.dom := same ▸ b.valid
    exact ⟨charge.1,fun z miss => (charge.pass valid z).mpr (mt Finset.mem_singleton.mpr miss)⟩
  have pass := replay s e f law ok
  refine ⟨(compulsory charge).2 _ core,off,pass,faithful s e f pass off,fun i => ⟨?_,?_⟩⟩
  · intro h
    rw [route,ite_eq_left h]
    exact ⟨rfl,charge⟩
  intro h
  rw [route,ite_eq_right h]
  exact ⟨rfl,s.correct _⟩

theorem amount (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (same : b.page=Shore.page A l) (side : Middle b y) (last : e o=s.last)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (core : Core (Shore.page A l) T) (d : ℕ) :
    Tolerates s e f T d ↔ SecondExchange.total K15Code.f (result s e f)=1 ∨ 0<d := by
  constructor
  · rintro ⟨S,_,cap,_,work⟩
    rcases (criterion s e f real big last law).mp work with one|hit
    · exact Or.inl one
    obtain ⟨z,_,m⟩ := hit T core
    exact Or.inr ((Finset.card_pos.mpr ⟨_,m⟩).trans_le cap)
  rintro (one|pos)
  · exact ⟨∅,Finset.empty_subset _,by simp,fun _ => Finset.notMem_empty _,
      (criterion s e f real big last law).mpr (.inl one)⟩
  obtain ⟨inT,off,ok,_⟩ := recenter s e f same side law core
  exact ⟨{y},Finset.singleton_subset_iff.mpr inT,by rw [Finset.card_singleton];exact pos,off,_,ok⟩

theorem exact_core (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (core : Core (Shore.page A l) T) :
    (∃ C, OnList s e f T C) ↔ SecondExchange.total K15Code.f (result s e f)=1 := by
  constructor
  · intro ok
    by_contra twist
    exact whole_impossible s e f core (active s e f big last law twist) ok
  intro unit
  obtain ⟨L,h⟩ := (criterion s e f (S:=∅) real big last law).mpr (.inl unit)
  exact ⟨L,faithful s e f h (fun _ => Finset.notMem_empty _),
    fun i => ⟨(h i).1,fun r _ => (h i).2 r (Finset.notMem_empty _)⟩⟩

theorem no_joint (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (core : Core (Shore.page A l) T) {ρ : Polynomial ℕ} (contract : Saturation.Drop.Contract ρ)
    (solve : Solves (Select.packet A l) T f s.earlier) :
    SecondExchange.total K15Code.f (result s e f)≠1 ∧
    ¬∃ L, OnList s e f T L := by
  have linked := s.instance_at real big core
  obtain ⟨yes,keep⟩ := exit_iff s e real big last law contract
  have no := linked.incompatible contract law solve
  have lost := mt (yes.trans keep).mp no
  exact ⟨lost,mt (exact_core s e f real big last law core).mp lost⟩

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.recenter
#print axioms CoastlineQ.Own.Cube.Plate.amount
#print axioms CoastlineQ.Own.Cube.Plate.exact_core
