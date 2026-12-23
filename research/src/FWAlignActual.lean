import FWAlignSlice

/-! On the actual selected pages the old saturation and new strict
    locator bound hold simultaneously. A single pair of constants precedes
    the requested scale and the allowed number of boards. -/
namespace FinalWeave.Alignment
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Port
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube (forcedSet)
open CoastlineQ.Own.Cube.Bundle (Trail)
open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open _root_.Weave.OddCube (Corner)
open Pairs (Input)
open scoped Classical
noncomputable section

set_option maxHeartbeats 2100000 in
theorem actual (s : Supply) :
    ∃ J K : ℕ, 0<J ∧ 0<K ∧ ∀ L d : ℕ,
    ∃ (u t n : ℕ) (B : Board (3*u)) (F H R : Bits → Bits) (T : Finset Bits)
      (P : Pairs B.page n) (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)),
      let M := 2^(3*u)
      L ≤ u ∧ B.page.length=J*2^u ∧ K<M ∧
      Trail.Final F H B.page (t+1) T ∧ B.page.length^6<K*(t+1) ∧
      (∃ Q, ∃ tree : Dialogue Bool (M-1) 0, B.solves Q tree ∧
        B.Balanced Finset.univ tree) ∧
      ¬(∃ bigger : Board (2*(3*u)), bigger.page=B.page) ∧
      ¬cover B.page (t+1) d ∧
      (∀ b, boardLocator B s P f e R b ↔ 3*u≤b) ∧
      (∀ b, LastStep.locator s P f e F H R T t b → M^2 < K*2^b) := by
  obtain ⟨R,_,src,_,_,_,_,_,_,m,q,_,_,K,_,_,_,_,pos,_,stages⟩ := Press.price_point s
  refine ⟨m.J,K,m.pos,pos,fun L d => ?_⟩
  obtain ⟨u,hi,large,_,_,_,x,B,y,h,T,r,e,tree,align,integr,P,f,_,_,_,group,_⟩ :=
    stages (max L (max (m.J^3) (max K (K*d))))
  let M := 2^(3*u)
  have growth : u<M := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : u≤3*u))
  have low : m.J^3<M := by omega
  have beyond : K*d<M := by omega
  have size := align.stage.data.size
  have power : M^2 ≤ B.page.length^6 := by
    have base : 2^u ≤ B.page.length := by rw [size];exact Nat.le_mul_of_pos_left _ m.pos
    change (2^(3*u))^2 ≤ _
    rw [←pow_mul,show 3*u*2=u*6 by omega,pow_mul]
    exact Nat.pow_le_pow_left base 6
  have strict := align.stage.entries.2
  have bound : B.page.length^6 < K*h := by
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left strict pos)
    rw [align.stage.packet]
    exact integr.2.2.2.2.2.2.1
  have time : h-1+1=h := Nat.sub_add_cancel (by omega : 1≤h)
  have cap : B.page.length^6 < K*(h-1+1) := by rw [time];exact bound
  have run : Trail.Final q.writer.fn q.reader.fn B.page (h-1+1) T := by
    rw [time,align.stage.packet]
    exact align.stage.trail.final
  let P' : Pairs B.page (dimension (Shore.page m.A x.val)) :=
    Eq.mp (congrArg (fun p => Pairs p (dimension (Shore.page m.A x.val)))
      align.stage.packet.symm) P
  have inj := group.1.matching.distinct
  refine ⟨u,h-1,_,B,q.writer.fn,q.reader.fn,R,T,P',f,e,by omega,size,by omega,
    run,cap,⟨_,tree,align.solves,align.balance⟩,no_square size low,?_,
    fun b => board_tags B run s P' f src inj (by omega),fun b loc => ?_⟩
  · intro cov
    have loss := block_count cap cov
    have own := board_bound B
    exact (loss.trans beyond).not_ge own
  have cnt := (LastStep.exact_tags run s P' f src B.valid inj (by omega)).mp loc
  exact (power.trans_lt cap).trans_le (Nat.mul_le_mul_left _ cnt)

end
end FinalWeave.Alignment
#print axioms FinalWeave.Alignment.actual
