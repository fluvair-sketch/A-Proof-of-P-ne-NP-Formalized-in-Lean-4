import OwnCubeObservationLive

/-! One possible terminal row can admit a commitment.
Two remaining rows in one core rule it out. This applies even
when the program has no correctness obligation on the current list. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Inspect
open Saturation hiding W
variable {p z c : W} {T B : Finset W} {L S R : List W}
    {k t : ℕ} {M : TM k} {F : W → W} {U : ℕ → ℕ}

theorem outside (core : Core p T) (ok : c∈cover p (T.erase z)) :
    z∈misses p c := by
  obtain ⟨r,h,bad⟩ := excludes core ok.1
  by_cases e : r=z
  · exact e ▸ bad
  exact ((missed.mp bad).2 (ok.2 r (Finset.mem_erase.mpr ⟨e,h⟩))).elim

theorem one_class (core : Core p T) (m : z∈T) (fee : c.length≤p.length^3)
    (same : ∀ r∈misses p c, Semantic.same p z r) :
    Least p (T.erase z) c := by
  have right : c∈cover p (T.erase z) := by
    refine ⟨fee,fun r h => ?_⟩
    obtain ⟨ne,a⟩ := Finset.mem_erase.mp h
    by_contra no
    exact ne (Semantic.unique core m a (same _ (missed.mpr ⟨core.typed r a,no⟩))).symm
  refine ⟨right,fun d ok r bad => missed.mpr ⟨(missed.mp bad).1,?_⟩⟩
  exact mt (same r bad d ok.1).mpr (missed.mp (outside core ok)).2

theorem mandatory_last (core : Core p T) (f : Fault p c z) :
    Least p (T.erase z) c := by
  apply one_class core ((compulsory f).2 _ core) f.1
  intro r m
  rw [solo f,Finset.mem_singleton] at m
  exact m.symm ▸ Semantic.refl p z

attribute [local irreducible] Head.names

theorem head_last {j l : ℕ} {A : TM j} {H : W → W}
    (real : Shore.real A l) (high : 131072≤(Shore.page A l).length)
    (choice : Default H) (core : Core (Shore.page A l) T)
    (m : z∈T) (home : Head.home A l z) :
    Least (Shore.page A l) (T.erase z) (H (Shore.page A l)) := by
  obtain ⟨good,eq⟩ := choice j A l real high
  refine one_class core m good.1 (fun r bad => ?_)
  rw [eq] at bad
  exact Semantic.lift (Head.same home (Head.mem.mp bad))

theorem all_live (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (gap : unread M p S t)
    (core : Core p T) : ¬T⊆live p (observed M p S t) := by
  intro all
  have pass (r) (m : r∈T) :
      (Feedback.Native.print F p S).length≤p.length^3 ∧ demand p (Feedback.Native.print F p S) r := by
    obtain ⟨w,d,ok,yes⟩ := live_iff.mp (all m)
    exact extension pick run h gap (checks.mp w) ok yes
  obtain ⟨z,inT⟩ := core_nonempty core
  exact core.whole ⟨_,(pass _ inT).1,fun r m => (pass _ (Finset.mem_toList.mp m)).2⟩

theorem no_skip (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (core : Core p T)
    (part : observed M p S t⊆T) (two : (observed M p S t).card+2≤T.card) :
    ¬unread M p S t :=
  fun gap => all_live pick run h gap core (two_left core part two).1

theorem locked (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (core : Core p T) (eq : S=L++z::R)
    (part : L.toFinset⊆T) (two : L.toFinset.card+2≤T.card) :
    2*p.length+5+2*S.length+L.length*Shore.width p<t := by
  by_contra! stop
  have low : t≤cellAt p S L.length := by unfold cellAt Inspect.start; omega
  obtain ⟨gap,sub⟩ := before_limit h eq low
  exact no_skip pick run h core (sub.trans part)
    ((Nat.add_le_add_right (Finset.card_le_card sub) 2).trans two) gap

theorem repeated_prefix (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p (L++[z]) t) (core : Core p T) (part : L.toFinset⊆T)
    (two : L.toFinset.card+2≤T.card) :
    2*p.length+7+(Shore.width p+2)*L.length<t := by
  have g := locked pick run h core (show L++[z]=L++z::[] from rfl) part two
  rw [List.length_append,List.length_singleton,Nat.mul_comm L.length] at g
  rw [Nat.add_mul]
  omega

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.mandatory_last
#print axioms CoastlineQ.Own.Cube.Observation.head_last
#print axioms CoastlineQ.Own.Cube.Observation.no_skip
#print axioms CoastlineQ.Own.Cube.Observation.locked
#print axioms CoastlineQ.Own.Cube.Observation.repeated_prefix
