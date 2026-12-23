import PaperGlobal
import PaperFresh

/-! For the Screen family even the complete labelled 64-cell spectrum
has precisely two possible values. An exact quotient therefore has
two fixed images on the whole family. Some physical position or the
end of the word must distinguish them. That observation is about the
effective predicate, not the unprocessed selector. -/
namespace Elevator.Paper.Spectrum
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

theorem form (b : Bool) (φ : CNF) (a : W) (i j : Corner) :
    occupies (Screen.board b φ) a i j ↔
      a.length=2 ∧ (j=i ∨ j=Cut.mate i ∧ Panel.active b φ=true) := by
  obtain ⟨link,label⟩ := Screen.shape b φ
  have v : Static.valid (Screen.board b φ) a ↔ a.length=2 :=
    ⟨fun s => (label a).mp s.1,fun len => (Screen.table b φ len).1⟩
  rw [occupies,v]
  apply and_congr_right
  intro len
  have p := (label a).mpr len
  have live := (Circuit.on_linked link p).1.symm.trans (Screen.table b φ len).2.1
  rw [(link a p).2.2.1.1 i j,live,Panel.active,decide_eq_true_eq]

theorem pair_iff (b c : Bool) (φ ψ : CNF) :
    Same (Screen.board b φ) (Screen.board c ψ) ↔ Panel.active b φ=Panel.active c ψ := by
  constructor
  · intro h
    have truth := decision h
    rw [Screen.language,Screen.language] at truth
    exact decide_eq_decide.mpr (not_iff_not.mp truth)
  · intro h a i j
    rw [form,form,h]

def A := Screen.board false (Screen.padding 0)
def B := Screen.board true (Screen.padding 0)

theorem endpoints : A∈Circuit.closed ∧ B∉Circuit.closed := by
  simp [A,B,Screen.language,Screen.sat]

def Exact (C : W → W) := ∀ y z, C y=C z ↔ Same y z

variable {C : W → W}
theorem two (h : Exact C) (b : Bool) (φ : CNF) :
    (C (Screen.board b φ)=C A ↔ Screen.board b φ∈Circuit.closed) ∧
    (C (Screen.board b φ)=C B ↔ Screen.board b φ∉Circuit.closed) := by
  simp [h _ _,A,B,pair_iff,Panel.active,Screen.sat,Screen.language]

theorem different (h : Exact C) : C A≠C B := by
  intro e
  exact endpoints.2 ((decision ((h _ _).mp e)).mp endpoints.1)

theorem position (h : Exact C) :
    ∃ (j : ℕ) (x : Option Bool), ∀ b φ,
      (C (Screen.board b φ))[j]?=x ↔ Screen.board b φ∈Circuit.closed := by
  have one : ∃ j : ℕ, (C A)[j]?≠(C B)[j]? := by
    by_contra! none
    exact different h (List.ext_getElem? none)
  obtain ⟨j,d⟩ := one
  refine ⟨j,(C A)[j]?,fun b φ => ?_⟩
  obtain ⟨p,q⟩ := two h b φ
  constructor
  · intro t
    by_contra no
    rw [q.mpr no] at t
    exact d t.symm
  · intro yes;rw [p.mpr yes]

theorem equal_size (h : Exact C) (eq : (C A).length=(C B).length) :
    ∃ (j : ℕ) (bit : Bool), ∀ b φ, j<(C (Screen.board b φ)).length ∧
      ((C (Screen.board b φ))[j]?=some bit ↔ Screen.board b φ∈Circuit.closed) := by
  obtain ⟨j,x,seen⟩ := position h
  have lt : j<(C A).length := by
    by_contra! large
    have left : (C A)[j]?=x := (seen false _).mpr endpoints.1
    have right : (C B)[j]?≠x := fun e => endpoints.2 ((seen true _).mp e)
    rw [List.getElem?_eq_none large] at left
    exact right ((List.getElem?_eq_none (eq.symm.trans_le large)).trans left)
  have value : (C A)[j]?=x := (seen false _).mpr endpoints.1
  rw [List.getElem?_eq_getElem lt] at value
  refine ⟨j,(C A)[j],fun b φ => ⟨?_,by rw [value];exact seen b φ⟩⟩
  obtain ⟨p,q⟩ := two h b φ
  by_cases e : Screen.board b φ∈Circuit.closed
  · rw [p.mpr e];exact lt
  · rw [q.mpr e];exact lt.trans_eq eq

theorem constant_test (h : Exact C) :
    ∃ L∈P, ∀ b φ, C (Screen.board b φ)∈L ↔ Screen.board b φ∈Circuit.closed := by
  let L : Language := {y | y=C A}
  have fp : L∈P := FPPred.mem_P (Board.eq_fp id_mem_FP (constFn_mem_FP (C A)))
  exact ⟨L,fp,fun b φ => (two h b φ).1⟩

theorem third (b : Bool) (φ : CNF) {a : W} (len : a.length=2) (t : W) :
    (Panel.image b φ a t)[2]?=some (Panel.active b φ) := by
  have e (m : Middle.State) (z : W) :
      (normal (Middle.board m z))[2]?=some m.2 := by
    change some (Middle.state (Middle.board m z)).2=_
    rw [Middle.board_state]
  rw [Panel.entire _ _ len,e]

end
end Elevator.Paper.Spectrum
#print axioms Elevator.Paper.Spectrum.pair_iff
#print axioms Elevator.Paper.Spectrum.position
#print axioms Elevator.Paper.Spectrum.equal_size
#print axioms Elevator.Paper.Spectrum.constant_test
#print axioms Elevator.Paper.Spectrum.third
