import OwnCubeObservationSlots

/-! The horizontal cut for a genuine list chooser. On any
feasible run that skipped an entire occurrence, every failed row
of its answer has a private core supported by actually read rows.
No core, history table or query cap is given to the machine. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Needle Inspect
variable {p c z : W} {S : List W} {k t : ℕ} {M : TM k} {F : W → W} {U : ℕ → ℕ}

def probes (M : TM k) (p : W) (S : List W) (t : ℕ) :=
  (sim M p).used (part S) t

def observed (M : TM k) (p : W) (S : List W) (t : ℕ) :=
  Slots.seen (probes M p S t) (Inspect.start S) S

def unread (M : TM k) (p : W) (S : List W) (t : ℕ) :=
  Slots.gap (probes M p S t) (Inspect.start S) S

structure Finished (M : TM k) (F : W → W) (p : W) (S : List W) (t : ℕ) : Prop where
  typed : widthOK p S
  run : ∃ f, M.reachesIn t (M.initCfg (pack p S)) f ∧ M.halted f ∧
    f.output.HasOutput (Feedback.Native.print F p S)

theorem from_list : c∈cover p S.toFinset ↔ agrees p c S := by
  simp only [cover,Set.mem_ofPred_eq,agrees,List.mem_toFinset]

theorem observed_sub : observed M p S t ⊆ S.toFinset := Slots.subset

theorem observed_type (h : widthOK p S) : observed M p S t ⊆ Checks p :=
  fun r m => checks.mpr (h r (List.mem_toFinset.mp (observed_sub m)))

theorem actual_read (h : Finished M F p S t) (m : z∈observed M p S t) :
    ∃ (L B : List W), S=L++z::B ∧ ∃ i<z.length, ∃ j<t, ∃ v,
      M.reachesIn j (M.initCfg (pack p S)) v ∧ v.state≠M.qhalt ∧
        v.input.head=cellAt p S L.length+i ∧ v.input.head≤j := by
  obtain ⟨L,B,eq,i,small,read⟩ := Slots.present.mp m
  obtain ⟨v,path,_,_⟩ := h.run
  have typed : widthOK p L := fun r g => h.typed r (eq.symm ▸ List.mem_append_left (z::B) g)
  have pos : 0<Inspect.start S+L.flatten.length+i := by unfold Inspect.start; omega
  obtain ⟨j,lt,u,reached,live,head,slow⟩ := Inspect.physical (x:=Inspect.part S) pos read path
  rw [flat typed] at head
  exact ⟨L,B,eq,i,small,j,lt,u,reached,live,by unfold cellAt; omega,slow⟩

theorem rerun (run : M.ComputesInTime F U) (h : Finished M F p S t)
    (w : z.length=Shore.width p) :
    Feedback.Native.print F p S =
      Feedback.Native.print F p (Slots.fill (probes M p S t) z (Inspect.start S) S) := by
  obtain ⟨v,path,stop,output⟩ := h.run
  by_contra diff
  obtain ⟨i,seen,changed⟩ := Inspect.must (x:=part S)
    (y:=part (Slots.fill (probes M p S t) z (Inspect.start S) S)) run diff path stop output
  exact changed (Slots.part_agree h.typed w i seen)

theorem extension (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (gap : unread M p S t) {r d : W}
    (width : r.length=Shore.width p) (ok : d∈cover p (observed M p S t))
    (passed : demand p d r) :
    let c := Feedback.Native.print F p S
    c.length≤p.length^3 ∧ demand p c r := by
  let L := Slots.fill (probes M p S t) r (Inspect.start S) S
  have typed : widthOK p L := by
    intro z member
    rcases Slots.allowed member with eq|hit
    · exact eq.symm ▸ width
    exact checks.mp (observed_type h.typed hit)
  have yes : agrees p d L := by
    refine ⟨ok.1,fun z member => ?_⟩
    rcases Slots.allowed member with eq|hit
    · exact eq.symm ▸ passed
    exact ok.2 z hit
  have new := pick _ L typed ⟨d,yes⟩
  dsimp only
  rw [rerun run h width]
  exact ⟨new.1,new.2 _ (Slots.included gap)⟩

theorem least_of_unread (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (feasible : ∃ d, agrees p d S) (gap : unread M p S t) :
    Least p (observed M p S t) (Feedback.Native.print F p S) := by
  have valid := pick p S h.typed feasible
  refine ⟨restriction observed_sub (from_list.mpr valid),fun d ok r bad => ?_⟩
  obtain ⟨width,failed⟩ := missed.mp bad
  refine missed.mpr ⟨width,fun passed => ?_⟩
  exact failed (extension pick run h gap width ok passed).2

theorem cut (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (feasible : ∃ d, agrees p d S) :
    let c := Feedback.Native.print F p S
    let B := observed M p S t
    ¬unread M p S t ∨
      (Least p B c ∧ Plate.Minimal p (misses p c) ∧
       ∀ r∈misses p c, ∃ T, Core p T ∧ T∩misses p c={r} ∧ T.erase r⊆B ∧ T.card≤B.card+1) := by
  by_cases g : unread M p S t
  · have best := least_of_unread pick run h feasible g
    have right : observed M p S t ⊆ Checks p := observed_type h.typed
    exact .inr ⟨best,minimal right best,fun _ bad => private_core best right bad⟩
  exact .inl g

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.actual_read
#print axioms CoastlineQ.Own.Cube.Observation.least_of_unread
#print axioms CoastlineQ.Own.Cube.Observation.cut
