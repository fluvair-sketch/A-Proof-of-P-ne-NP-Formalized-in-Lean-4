import InfinityFace

/-! # Synchronous genuine prefix updates on full observation lifts

No common finite resolution is imposed. The two input lifts are fixed
before time starts. Appending the same word is FP, so all public tests
pull back. The negative lift stays negative; the positive lift is never
terminal at any standard time while the split survives.
-/
namespace PrefixMotion
open LivePairs LiveFork FixedTests CheckedMenu FullExterior Filter Complexity
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical
noncomputable section

def push (u : Lift) (s : Word) : Lift := u.map (fun q => LiveFork.append q s)

theorem code (q : Query) (s : Word) : packed (LiveFork.append q s) = packed q ++ s :=
  (List.append_assoc _ _ _).symm

theorem shared {u v : Lift} (e : same u v) (s : Word) : same (push u s) (push v s) := by
  funext i;apply decide_eq_decide.mpr
  have fp : (fun z : Word => z ++ s) ∈ FP :=
    Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP s)
  have back := FullExterior.test e _ (mem_P_preimage fp i.property)
  change (∀ᶠ q in (u : Filter Query), packed (LiveFork.append q s) ∈ i.val) ↔
    (∀ᶠ q in (v : Filter Query), packed (LiveFork.append q s) ∈ i.val)
  simp_rw [code];exact back

theorem inherited {q : Query} {s : Word} (h : yes (LiveFork.append q s)) : yes q := by
  obtain ⟨w,h,p⟩ := h
  exact ⟨w,h,(List.prefix_append _ _).trans p⟩

theorem dead {v : Lift} (no : ¬positive v) (s : Word) : ¬positive (push v s) := by
  intro h
  change ∀ᶠ q in (v : Filter Query), yes (LiveFork.append q s) at h
  exact no (h.mono fun _ goodQ => inherited goodQ)

theorem never_done {u v : Lift} (split : opposed u v) :
    ∀ᶠ q in (u : Filter Query), ¬ Witness q.1 q.2 := by
  let echo : Program := ⟨pairSnd,pairSnd_mem_FP⟩
  have rejected : (NoRepair.win echo)ᶜ ∈ u :=
    Ultrafilter.compl_mem_iff_notMem.mpr (lost split echo)
  refine (show ∀ᶠ q in (u : Filter Query), ¬good echo q from rejected).mono ?_
  intro q n ok;apply n
  change Follow.Ext q (pairSnd (pair q.1 q.2))
  rw [pairSnd_pair];exact ⟨ok,List.prefix_rfl⟩

theorem preserve {u v : Lift} (s : Word) (h : opposed u v) :
    opposed (push u s) (push v s) ↔ positive (push u s) :=
  ⟨fun x => x.2.1,fun p => ⟨shared h.1 s,p,dead h.2.2 s⟩⟩

theorem join (u : Lift) (s t : Word) : push (push u s) t = push u (s++t) := by
  unfold push
  rw [Ultrafilter.map_map]
  congr 1
  funext q;simp [LiveFork.append]

theorem unchanged (u : Lift) : push u [] = u := by
  have id' : (fun q : Query => LiveFork.append q []) = id := by funext q;simp [LiveFork.append]
  rw [push,id',Ultrafilter.map_id]
end
end PrefixMotion
