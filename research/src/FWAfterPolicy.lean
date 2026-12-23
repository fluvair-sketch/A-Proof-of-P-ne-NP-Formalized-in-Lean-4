import FWAfterBook

/-! Two orders of play, using the candidate submitted before a challenge.
    The common checks can be represented by two short words. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open BarrierRoundTrip

def contest (p c e r j y : Bits) :=
  y=r ∨ y=j ∨ (y.length=Shore.width p ∧ demand p c y ∧ demand p e y)

def nextRow (p r j v : Bits) : Bits := if demand p v r then j else r
def answer (p c e y : Bits) : Bits := if demand p e y then e else c

theorem late (x : Turn p c d r e j) (fee : c.length≤p.length^3) (y : Bits)
    (yes : contest p c e r j y) : reply p c e y (answer p c e y) := by
  unfold answer
  split
  · rename_i h
    exact ⟨x.maximal.1,fun _ _ _ h => h,h⟩
  rename_i bad
  refine ⟨fee,fun _ _ h _ => h,?_⟩
  rcases yes with h|h|h
  · exact (bad (h.symm ▸ x.minimalLoss.2.1)).elim
  · exact h.symm ▸ x.loss.2.1
  exact h.2.1

theorem early (x : Turn p c d r e j) (v : Bits) (fee : v.length≤p.length^3)
    (keep : shared p c e v) :
    let y := nextRow p r j v
    (y=r ∨ y=j) ∧ y.length=Shore.width p ∧ ¬demand p v y := by
  dsimp only [nextRow]
  by_cases b : demand p v r
  · rw [ite_eq_left b]
    exact ⟨.inr rfl,x.loss.1,fun yes => x.blocked v fee keep ⟨b,yes⟩⟩
  rw [ite_eq_right b]
  exact ⟨.inl rfl,x.submitted.2.1,b⟩

theorem cycle (x : Turn p c d r e j) :
    nextRow p r j c=r ∧ answer p c e r=e ∧
    nextRow p r j e=j ∧ answer p c e j=c ∧ c≠e := by
  exact ⟨ite_eq_right x.submitted.2.2.2,ite_eq_left x.minimalLoss.2.1,
    ite_eq_left x.minimalLoss.2.1,ite_eq_right x.loss.2.2,
    fun eq => x.loss.2.2 (eq ▸ x.loss.2.1)⟩

/-- Positions are public. Following a previous answer requires no
    listing of the whole core or of the original history. -/
def words (p c e r j v : Bits) :=
  Complexity.pair (Complexity.pair (Complexity.pair (Complexity.pair
    (Complexity.pair p c) e) r) j) v

def compact (W : Bits → Bits) := ∀ p c d r e j, Turn p c d r e j →
  ∀ v : Bits, v.length≤p.length^3 →
    let y := W (words p c e r j v)
    contest p c e r j y ∧ y.length=Shore.width p ∧ ¬demand p v y ∧
      (shared p c e v → y=nextRow p r j v)

/-- No collapse is needed for the two-row response itself. -/
theorem policies :
    ∃ X Y : Bits → Bits, X∈FP ∧ Y∈FP ∧
      ∀ p c e r j v, X (words p c e r j v)=nextRow p r j v ∧
        Y (words p c e r j v)=answer p c e v := by
  have pc3 := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have pc2 := mem_FP_comp pc3 pairFst_mem_FP
  have pc := mem_FP_comp pc2 pairFst_mem_FP
  have hp := mem_FP_comp pc pairFst_mem_FP
  have hc := mem_FP_comp pc pairSnd_mem_FP
  have he := mem_FP_comp pc2 pairSnd_mem_FP
  have hr := mem_FP_comp pc3 pairSnd_mem_FP
  have hj := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  refine ⟨_,_,(AfterSelect.demand_fp hp pairSnd_mem_FP hr).ite_mem_FP hj hr,
    (AfterSelect.demand_fp hp he pairSnd_mem_FP).ite_mem_FP he hc,fun p c e r j v => ?_⟩
  simp only [words,Function.comp_apply,pairFst_pair,pairSnd_pair,nextRow,answer,and_self]

theorem refute (eq : Complexity.P=Complexity.NP) : ∃ W∈FP, compact W := by
  obtain ⟨X,_,fp,_,law⟩ := policies
  obtain ⟨J,fast,find⟩ := AfterSelect.triple eq
  have pc3 := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have pc2 := mem_FP_comp pc3 pairFst_mem_FP
  have pc := mem_FP_comp pc2 pairFst_mem_FP
  have hp := mem_FP_comp pc pairFst_mem_FP
  have he := mem_FP_comp pc2 pairSnd_mem_FP
  have search := mem_FP_comp (mem_FP_pair (mem_FP_pair pc pairSnd_mem_FP) he) fast
  refine ⟨_,(AfterSelect.demand_fp hp pairSnd_mem_FP fp).ite_mem_FP search fp,
    fun p c d r e j x v fee => ?_⟩
  dsimp only
  rw [(law p c e r j v).1]
  simp only [words,Function.comp_apply,pairFst_pair,pairSnd_pair]
  by_cases missed : demand p v (nextRow p r j v)
  · rw [ite_eq_left missed]
    have bad : ¬shared p c e v := fun h => (early x v fee h).2.2 missed
    have ex : ∃ i, AfterSelect.changeAt p c v e i := by
      unfold AfterImprove.shared at bad
      push Not at bad
      obtain ⟨i,len,l,k,no⟩ := bad
      exact ⟨i,len,l,no,k⟩
    obtain ⟨len,l,no,k⟩ := find p c v e ex
    exact ⟨.inr (.inr ⟨len,l,k⟩),len,no,fun h => (bad h).elim⟩
  rw [ite_eq_right missed]
  by_cases b : demand p v r
  · have val : nextRow p r j v=j := ite_eq_left b
    exact ⟨.inr (.inl val),val.symm ▸ x.loss.1,missed,fun _ => rfl⟩
  have val : nextRow p r j v=r := ite_eq_right b
  exact ⟨.inl val,val.symm ▸ x.submitted.2.1,missed,fun _ => rfl⟩

end
end FinalWeave.After
#print axioms FinalWeave.After.early
#print axioms FinalWeave.After.late
#print axioms FinalWeave.After.cycle
#print axioms FinalWeave.After.policies
#print axioms FinalWeave.After.refute
