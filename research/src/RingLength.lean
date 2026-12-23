import RingFibre

/-! Each legal record can be made exactly |F|+1 bits on the
same actual formula without changing its address, its header or
its phase. The universal test can use only those full-width words. -/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests BarrierRoundTrip
open scoped Classical
noncomputable section

def length (y : W) := (pairFst y).length+1
def normalize (y w : W) := w ++ List.replicate (length y-w.length) false
def uniformPath (y a w : W) := path y a w ∧ w.length=length y

theorem normalized_fp :
    (fun z => normalize (pairFst z) (pairSnd z))∈FP := by
  have l := (UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)).add (UnaryFn.const 1)
  exact Cobham.appendFn_mem_FP pairSnd_mem_FP
    ((l.sub (UnaryFn.length pairSnd_mem_FP)).replicate_mem_FP false)

theorem keep {y a w : W} (s : Static.valid y a) (p : path y a w) :
    uniformPath y a (normalize y w) ∧ phase (normalize y w)=phase w ∧
      Stars.owner y (normalize y w)=Stars.owner y w ∧ w <+: normalize y w := by
  have pref : w <+: normalize y w := List.prefix_append _ _
  obtain ⟨i,j,v⟩ := p
  have witness : SAT.ThreeSAT.Witness (pairFst y) w := v.1
  have le : w.length≤length y := SAT.ThreeSAT.witness_length_le _ _ witness
  have len : (normalize y w).length=length y := by
    rw [normalize,List.length_append,List.length_replicate];omega
  have updated : Follow.Ext (SecondExchange.cell (Static.base y) (Static.main a) i j)
      (normalize y w) := by
    obtain ⟨⟨φ,e,_,h⟩,three⟩ := witness
    exact ⟨⟨⟨φ,e,len.le,(SAT.CNF.eval_append_replicate_false _ _ _).trans h⟩,
      three⟩,v.2.trans pref⟩
  have p1 : path y a (normalize y w) := ⟨i,j,updated⟩
  refine ⟨⟨p1,len⟩,?_,(returns s p1).trans (returns s ⟨i,j,v⟩).symm,pref⟩
  have e := (position s _ _ updated).trans (position s _ _ v).symm
  exact (by decide : ∀ p q : Bool, (p=false ↔ q=false) → p=q) _ _ e

def fullRing (y a : W) :=
  Static.valid y a ∧ ∃ u, uniformPath y a u ∧
    ∀ v, uniformPath y a v → fitsAt y a u v

theorem full_iff (y a : W) : fullRing y a ↔ completeAt y a := by
  constructor
  · rintro ⟨s,u,hu,h⟩
    apply (can_cut y a).1.mpr
    refine ⟨s,u,hu.1,fun v hv => ?_⟩
    obtain ⟨p,kept,_⟩ := keep s hv
    exact (join s hu.1 hv).mpr (((join s hu.1 p.1).mp (h _ p)).trans kept)
  · rintro ⟨s,h⟩
    have p := (keep s (first s)).1
    exact ⟨s,_,p,fun _ q => h _ p.1 _ q.1⟩

theorem expose {y a : W} (s : Static.valid y a) :
    twoSides y a ↔ ∃ u v, uniformPath y a u ∧ uniformPath y a v ∧
      Stars.owner y u=a ∧ Stars.owner y v=a ∧ ¬fitsAt y a u v := by
  constructor
  · intro h
    obtain ⟨u,p,f⟩ := h false
    obtain ⟨v,q,t⟩ := h true
    obtain ⟨i,l,_⟩ := keep s p
    obtain ⟨j,r,_⟩ := keep s q
    refine ⟨_,_,i,j,returns s i.1,returns s j.1,?_⟩
    rw [join s i.1 j.1,l,r,f,t];decide
  · rintro ⟨u,v,p,q,_,_,no⟩
    by_contra absent
    exact no (((at_address s).1.mpr absent).2 u p.1 v q.1)

theorem length_class :
    {y : W | ∃ a, fullRing y a}=closed := by
  ext y
  exact exists_congr fun a => full_iff y a

end
end Elevator.Circuit
#print axioms Elevator.Circuit.keep
#print axioms Elevator.Circuit.full_iff
#print axioms Elevator.Circuit.expose
