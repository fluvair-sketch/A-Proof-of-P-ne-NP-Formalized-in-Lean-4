import PaperHistory
import PaperResidual

/-! Name the sole input to the reverse expansion explicitly.
Every address can be chosen AFTER compression. Every agreed
continuation, every full ring and both obstruction branches are
evaluated on that representative. -/
namespace Elevator.Paper.Spectrum
open Complexity BarrierRoundTrip LivePairs SecondExchange
open scoped Classical
noncomputable section

def Survives (y w : W) :=
  Same y w ∧ (w∈Circuit.closed ↔ y∈Circuit.closed) ∧
  (∀ a t, Panel.joint (Panel.pack w a t)=Panel.joint (Panel.pack y a t)) ∧
  ∀ a, (Static.valid y a ↔ Static.valid w a) ∧
    (Circuit.allHistories y a ↔ Circuit.allHistories w a) ∧
    (Static.valid y a →
      Static.value (Static.base y) a=Static.value (Static.base w) a ∧
      (∀ n : ℕ, 0<n → (Circuit.sharedRing y a n ↔ Circuit.sharedRing w a n)) ∧
      (∀ G, Circuit.Compile G →
        (∀ b p, Stars.live (G y) (Circuit.key a b p) ↔ Stars.live (G w) (Circuit.key a b p)) ∧
        ∀ σ, Circuit.cycle σ → (Circuit.splitAt G σ y a ↔ Circuit.splitAt G σ w a)))

theorem save (y : W) : Survives y (fold y) := by
  have e := represents y
  refine ⟨e,(decision e).symm,later y,fun a => ⟨legal e a,?_,fun v => ?_⟩⟩
  · rw [Circuit.history_iff,Circuit.history_iff,address e]
  have v' := (legal e a).mp v
  refine ⟨scalar e v,fun n pos => ?_,fun _ g => ⟨reverse g e v,fun σ cycle => ?_⟩⟩
  · rw [Circuit.one_ring v n pos,Circuit.one_ring v' n pos,address e]
  · rw [Circuit.local_split g cycle v,Circuit.local_split g cycle v',address e]

theorem expansion :
    ∃ G, Circuit.Compile G ∧ G∈FP ∧
      ∀ y, let w := fold y; Shores.linked (G w) ∧
        ∀ σ, Circuit.cycle σ →
          (w∈Circuit.fullTour G σ ↔ y∈Circuit.closed) ∧
          (w∈Circuit.obstruction G σ ↔ y∉Circuit.closed) := by
  obtain ⟨G,g⟩ := Circuit.build
  refine ⟨G,g,g.fp,fun y => ⟨g.linked _,fun _ c => ?_⟩⟩
  rw [Circuit.tour_eq g c,Circuit.opposite_problem g c,Set.mem_compl_iff]
  exact ⟨(save y).2.1,not_congr (save y).2.1⟩

theorem main :
    (∀ y, Survives y (fold y) ∧ (fold y).length≤y.length ∧ fold (fold y)=fold y) ∧
    Exact fold ∧
    (fold∈FP ↔ P=NP) ∧
    ((∃ C∈FP, Exact C) ↔ P=NP) ∧
    (∀ x, fold (Boundary.before x)=fold (Boundary.after x) ↔ x∉SAT.language) ∧
    (∃ (j : ℕ) (d : Bool), ∀ b φ, j<(fold (Screen.board b φ)).length ∧
      ((fold (Screen.board b φ))[j]?=some d ↔ Screen.board b φ∈Circuit.closed)) := by
  refine ⟨fun y => ⟨save y,shortest (equivalence.refl _),idempotent _⟩,canonical,
    complete_cost,?_,erased,one_position⟩
  constructor
  · rintro ⟨C,p,h⟩
    have z (x : W) : Boundary.Equal C x ↔ Boundary.sameTask x :=
      (h _ _).trans ((contrast x).trans (Boundary.label x).symm)
    exact Boundary.exact_cost.mp ⟨_,p,fun x => (z x).mp,fun x => (z x).mpr⟩
  · exact fun eq => ⟨_,complete_cost.mpr eq,canonical⟩

end
end Elevator.Paper.Spectrum
#print axioms Elevator.Paper.Spectrum.save
#print axioms Elevator.Paper.Spectrum.expansion
#print axioms Elevator.Paper.Spectrum.main
