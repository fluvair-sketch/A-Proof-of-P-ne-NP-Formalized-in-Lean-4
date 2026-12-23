import OwnCubeObservationCut

/-! A stopping obstruction even on lists on which the chooser
has no correctness obligation. Only the feasible completions
of the original run are used. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Inspect
variable {p c z : W} {S : List W} {T B : Finset W} {k t : ℕ}
    {M : TM k} {F : W → W} {U : ℕ → ℕ}

def Near (p : W) (B : Finset W) :=
  ∃ T, Core p T ∧ ∃ r, T ⊆ insert r B

theorem core_nonempty (g : Core p T) : T.Nonempty := by
  by_contra empty
  exact g.whole ⟨[],Nat.zero_le _,fun r m => (empty ⟨r,Finset.mem_toList.mp m⟩).elim⟩

theorem near (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (g : Core p T) (gap : unread M p S t) :
    Near p (observed M p S t) := by
  let c := Feedback.Native.print F p S
  obtain ⟨z,mem⟩ := core_nonempty g
  have fails : ∃ r∈T, ¬(c.length≤p.length^3 ∧ demand p c r) := by
    by_contra no
    have each (r) (m : r∈T) : c.length≤p.length^3 ∧ demand p c r :=
      Classical.byContradiction fun bad => no ⟨r,m,bad⟩
    exact g.whole ⟨c,(each _ mem).1,fun r m => (each r (Finset.mem_toList.mp m)).2⟩
  obtain ⟨r,m,bad⟩ := fails
  have no : ¬ fits p (insert r (observed M p S t)) := by
    rintro ⟨d,yes⟩
    have agree := covers.mpr yes
    exact bad (extension pick run h gap (g.typed _ m)
      (restriction (Finset.subset_insert _ _) agree) (agree.2 _ (Finset.mem_insert_self ..)))
  have sub : insert r (observed M p S t) ⊆ Checks p :=
    Finset.insert_subset (checks.mpr (g.typed _ m)) (observed_type h.typed)
  obtain ⟨K,incl,core⟩ := inside_core (fun _ a => checks.mp (sub a)) no
  exact ⟨K,core,r,incl⟩

theorem Near.up {L : Finset W} (n : Near p B) (sub : B⊆L) : Near p L := by
  obtain ⟨K,g,r,m⟩ := n
  exact ⟨K,g,r,m.trans (Finset.insert_subset_insert r sub)⟩

theorem Near.count (n : Near p B) (a : ℕ) (bound : ∀ T, Core p T → a≤T.card) :
    a≤B.card+1 := by
  obtain ⟨K,core,r,sub⟩ := n
  exact (bound K core).trans ((Finset.card_le_card sub).trans (Finset.card_insert_le r B))

theorem Near.forced (n : Near p B) : (forcedSet p \ B).card ≤ 1 := by
  obtain ⟨T,core,r,sub⟩ := n
  have one : forcedSet p \ B ⊆ {r} := by
    intro z hz
    obtain ⟨m,d⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_singleton.mpr
      ((Finset.mem_insert.mp (sub (all_cores core m))).resolve_right d)
  exact (Finset.card_le_card one).trans_eq (Finset.card_singleton r)

theorem Near.other (n : Near p B) (missing : z∈forcedSet p) (off : z∉B)
    (meet : Hits p T) (away : z∉T) : ∃ r∈T, r∈B := by
  obtain ⟨K,core,r,sub⟩ := n
  have eq := (Finset.mem_insert.mp (sub (all_cores core missing))).resolve_right off
  obtain ⟨x,hx,inside⟩ := meet K core
  exact ⟨x,inside,(Finset.mem_insert.mp (sub hx)).resolve_left
    (fun same => away ((same.trans eq.symm) ▸ inside))⟩

theorem slots (h : Finished M F p S t) (full : ¬unread M p S t)
    (L : List W) (x : W) (R : List W) (eq : S=L++x::R) :
    ∃ i<x.length, ∃ j<t, ∃ v, M.reachesIn j (M.initCfg (pack p S)) v ∧
      v.state≠M.qhalt ∧ v.input.head=cellAt p S L.length+i ∧ v.input.head≤j := by
  have used : Slots.hit (probes M p S t) (Inspect.start S+L.flatten.length) x :=
    Classical.byContradiction fun no => full ⟨L,x,R,eq,no⟩
  obtain ⟨i,small,read⟩ := used
  obtain ⟨v,path,_,_⟩ := h.run
  have typed : widthOK p L := fun r g => h.typed r (eq.symm ▸ List.mem_append_left (x::R) g)
  have pos : 0<Inspect.start S+L.flatten.length+i := by unfold Inspect.start; omega
  obtain ⟨j,lt,u,reached,live,head,slow⟩ := Inspect.physical (x:=Inspect.part S) pos read path
  rw [flat typed] at head
  exact ⟨i,small,j,lt,u,reached,live,by unfold cellAt; omega,slow⟩

theorem scan (pick : chooses F) (run : M.ComputesInTime F U)
    (h : Finished M F p S t) (g : Core p T)
    (small : ¬Near p S.toFinset) :
    ¬unread M p S t ∧ ∀ L x R, S=L++x::R → cellAt p S L.length<t := by
  have full : ¬unread M p S t := by
    intro gap
    obtain ⟨K,core,r,sub⟩ := near pick run h g gap
    exact small ⟨K,core,r,sub.trans (Finset.insert_subset_insert r observed_sub)⟩
  refine ⟨full,fun L x R eq => ?_⟩
  obtain ⟨i,_,j,before,v,_,_,head,slow⟩ := slots h full L x R eq
  omega

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.near
#print axioms CoastlineQ.Own.Cube.Observation.Near.forced
#print axioms CoastlineQ.Own.Cube.Observation.Near.other
#print axioms CoastlineQ.Own.Cube.Observation.scan
