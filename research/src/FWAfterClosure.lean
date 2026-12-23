import FWAfterCore
import FWAfterSelect

/-! Keep the actual submitted replacement until the prescribed
    maximal extension is applied. Every surviving loss is an original
    loss. Its obstruction can depend on the loss; no common single
    failure of the old code is assumed. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own
open CoastlineQ.Own.Cube.Bundle (Alone)
open Feedback.Native (demand)
open LoopMax (preserves)
open scoped Classical
noncomputable section
variable {p c d e r j : Bits} {G : Bits → Bits}

theorem frozen_loss (full : LastStep.maximal p e) (miss : lost p c e j)
    (u : Bits) (fee : u.length≤p.length^3) (keep : preserves p e u) :
    ¬demand p u j :=
  fun hit => miss.2.2 (full.2 u fee keep j miss.1 hit)

theorem loss_core (price : c.length≤p.length^3) (full : LastStep.maximal p e)
    (miss : lost p c e j) :
    ∃ U, FinalWeave.Cube.Core p U ∧ Alone p U e j ∧ ∃ k∈U, lost p e c k := by
  obtain ⟨D,m⟩ := FinalWeave.Cube.pool (Shore.width p)
  let K := D.filter fun k => demand p e k
  let S := insert j K
  have typed (k : Bits) (hk : k∈S) : k.length=Shore.width p := by
    rcases Finset.mem_insert.mp hk with h|h
    · exact h.symm ▸ miss.1
    exact (m k).mp (Finset.mem_filter.mp h).1
  have blocked : ¬FinalWeave.Cube.fits p S := by
    rintro ⟨u,fee,pass⟩
    have keep : preserves p e u := fun k width ok =>
      pass k (Finset.mem_toList.mpr (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨(m k).mpr width,ok⟩)))
    exact frozen_loss full miss u fee keep (pass j (Finset.mem_toList.mpr
      (Finset.mem_insert_self ..)))
  obtain ⟨U,sub,core⟩ := Cube.inside_core typed blocked
  have only (k) (hk : k∈U) : ¬demand p e k ↔ k=j := by
    refine ⟨fun no => ?_,fun eq => eq.symm ▸ miss.2.2⟩
    rcases Finset.mem_insert.mp (sub hk) with eq|h
    · exact eq
    exact (no (Finset.mem_filter.mp h).2).elim
  have atJ : j∈U := by
    by_contra absent
    exact core.whole ⟨e,full.1,fun k hk => Classical.byContradiction fun bad =>
      absent (((only k (Finset.mem_toList.mp hk)).mp bad) ▸ (Finset.mem_toList.mp hk))⟩
  refine ⟨U,core,⟨atJ,full.1,only⟩,?_⟩
  have fails : ¬∀ k∈U, demand p c k :=
    fun h => core.whole ⟨c,price,fun k hk => h k (Finset.mem_toList.mp hk)⟩
  push Not at fails
  obtain ⟨k,hk,bad⟩ := fails
  have diff : k≠j := fun eq => bad (eq.symm ▸ miss.2.1)
  exact ⟨k,hk,core.typed _ hk,Classical.byContradiction fun no => diff ((only _ hk).mp no),bad⟩

def blocked_loss (p c d e j : Bits) :=
  lost p c d j ∧
  (∀ u : Bits, u.length≤p.length^3 → preserves p e u → ¬demand p u j) ∧
  ∃ U, FinalWeave.Cube.Core p U ∧ Alone p U e j ∧ ∃ k∈U, lost p e c k

structure ClosedChange (G : Bits → Bits) (p c d r e : Bits) : Prop where
  top : LastStep.maximal p e
  keeps : preserves p d e
  gain : move p c e r
  fixedPoint : G (pair p e)=e
  stable : LastStep.maximal p d → e=d
  exists_loss : ∃ j, lost p c e j
  all_losses : ∀ j, lost p c e j → blocked_loss p c d e j

theorem closure (law : Loop.liftSpec G) (top : LastStep.maximal p c)
    (step : move p c d r) : ClosedChange G p c d r (G (pair p d)) := by
  let e := G (pair p d)
  obtain ⟨full,keep,fix,stable⟩ := law p d step.1
  have gain : move p c e r :=
    ⟨full.1,step.2.1,keep r step.2.1 step.2.2.1,step.2.2.2⟩
  refine ⟨full,keep,gain,fix,stable,?_,fun j miss => ?_⟩
  · have no := must_lose top gain
    unfold preserves at no
    push Not at no
    exact no
  exact ⟨⟨miss.1,miss.2.1,fun h => miss.2.2 (keep j miss.1 h)⟩,
    frozen_loss full miss,loss_core top.1 full miss⟩

/-- One extension program and one post-commitment loss selector, fixed
    before the page, the two codes and the newly repaired test. -/
theorem uniform_closure (eq : Complexity.P=Complexity.NP) :
    ∃ G∈FP, Loop.liftSpec G ∧ ∃ J∈FP, ∀ p c d r,
      LastStep.maximal p c → move p c d r →
      let e := G (pair p d)
      let j := J (pair (pair p c) e)
      ClosedChange G p c d r e ∧ lost p c e j ∧ blocked_loss p c d e j := by
  obtain ⟨f,fp,law⟩ := Loop.upgrade eq
  obtain ⟨j,jp,select⟩ := AfterSelect.uniform eq
  refine ⟨f,fp,law,j,jp,fun p c d r top step => ?_⟩
  have good := closure law top step
  have hit := select _ _ _ (must_lose top good.gain)
  exact ⟨good,hit,good.all_losses _ hit⟩

end
end FinalWeave.After
#print axioms FinalWeave.After.frozen_loss
#print axioms FinalWeave.After.loss_core
#print axioms FinalWeave.After.closure
#print axioms FinalWeave.After.uniform_closure
