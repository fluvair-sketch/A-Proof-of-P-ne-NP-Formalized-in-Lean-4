import OwnCubeBlockData
import OwnCubeBundleKeep
import OwnCubeFence
import OwnCubeCharge

/-! Two private failures in one core. A false old premise of the
other circuit rescues a KEEP failure. Only tests in the given core
are used, including its original INIT and FORBID rows. -/
namespace CoastlineQ.Own.Cube.Block
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open FinalWeave.Cube
open Quant
open NativeJoin (meet)
open Pinned (GoodAt)
open Bundle (Alone)
noncomputable section

variable {P : Packet} {C D G : RawCircuit} {r s : Bits} {T : Finset Bits}

private theorem swap (P : Packet) (C D : RawCircuit) :
    meet (inv P C) (inv P D) = meet (inv P D) (inv P C) := by
  funext t m a v
  exact Bool.and_comm _ _

private theorem common (left : GoodAt P (inv P C) r) (right : GoodAt P (inv P D) r) :
    GoodAt P (meet (inv P C) (inv P D)) r := by
  unfold GoodAt testTrialBits at *
  cases h : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [h] at left right
    apply NativeJoin.safe
    cases z with
    | forbid => exact .inl left
    | _ => exact ⟨left,right⟩

theorem rescue (C : RawCircuit) (stop : Stops P D r) :
    GoodAt P (meet (inv P C) (inv P D)) r := by
  obtain ⟨t,m,a,v,dec,off⟩ := stop
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition]
  intro _ old
  exact (Bool.false_ne_true (off.symm.trans (lift_prior old).2)).elim

theorem must_stop {t : ℕ} (row : Slice.Decoded P t r) (bad : ¬GoodAt P (inv P C) r)
    (both : GoodAt P (meet (inv P C) (inv P D)) r) : Stops P D r := by
  obtain ⟨m,a,v,dec⟩ := row
  refine ⟨t,m,a,v,dec,Bool.eq_false_iff.mpr fun on => bad ?_⟩
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition] at both ⊢
  intro active old
  have all := both active (by simp [NativeJoin.prior_meet,old,on])
  exact (Bool.and_eq_true _ _).mp all |>.1

variable {k : ℕ} (A : TM k) (i : ℕ)

theorem worker (C : RawCircuit) (r : Bits) :
    demand (Shore.page A i) C.encode r ↔
      GoodAt (Select.packet A i) (inv (Select.packet A i) C) r := by
  rw [Migrate.demand_iff,Migrate.On,Shore.worker]
  exact ⟨fun h => (List.cons.inj h).1,fun h => congrArg (fun b => [b]) h⟩

variable (left : Alone (Shore.page A i) T C.encode r) (right : Alone (Shore.page A i) T D.encode s)
include left right

theorem pass (stopD : Stops (Select.packet A i) D r) (stopC : Stops (Select.packet A i) C s) :
    ∀ z∈T, GoodAt (Select.packet A i) (meet (inv (Select.packet A i) C) (inv (Select.packet A i) D)) z := by
  intro z mem
  by_cases l : z=r
  · rw [l]; exact rescue C stopD
  by_cases d : z=s
  · rw [d,swap]; exact rescue D stopC
  apply common
  · exact (worker A i C z).mp (Classical.byContradiction fun bad =>
      l ((left.2.2 z mem).mp bad))
  exact (worker A i D z).mp (Classical.byContradiction fun bad =>
    d ((right.2.2 z mem).mp bad))

theorem pass_iff {t u : ℕ} (dr : Slice.Decoded (Select.packet A i) t r) (ds : Slice.Decoded (Select.packet A i) u s) :
    (∀ z∈T, GoodAt (Select.packet A i) (meet (inv (Select.packet A i) C) (inv (Select.packet A i) D)) z) ↔
      Stops (Select.packet A i) D r ∧ Stops (Select.packet A i) C s := by
  refine ⟨fun all => ?_,fun h => pass A i left right h.1 h.2⟩
  have badC := mt (worker A i C r).mpr ((left.2.2 r left.1).mpr rfl)
  have badD := mt (worker A i D s).mpr ((right.2.2 s right.1).mpr rfl)
  exact ⟨must_stop dr badC (all _ left.1),
    must_stop ds badD (by rw [swap];exact all _ right.1)⟩

variable (core : Core (Shore.page A i) T) (stopD : Stops (Select.packet A i) D r) (stopC : Stops (Select.packet A i) C s)
include core stopD stopC

/-- Even a different implementation of this conjunction must exceed
the unchanged budget. There is no assumption on rows outside T. -/
theorem necessary (realizes : inv (Select.packet A i) G = meet (inv (Select.packet A i) C) (inv (Select.packet A i) D)) :
    (Shore.page A i).length^3 < G.encode.length := by
  by_contra! short
  apply core.whole
  refine ⟨G.encode,short,fun z mem => ?_⟩
  rw [worker,realizes]
  exact pass A i left right stopD stopC z (Finset.mem_toList.mp mem)

def cost (w : ℕ) (C D : RawCircuit) :=
  C.encode.length + Charge.extra w (Nat.sqrt (2*C.encode.length)) D.length

theorem price (wfC : C.WellFormed (width (Select.packet A i).w)) (wfD : D.WellFormed (width (Select.packet A i).w)) :
    (Shore.page A i).length^3 < min (cost (width (Select.packet A i).w) C D) (cost (width (Select.packet A i).w) D C) := by
  obtain ⟨_,_,a,h⟩ := Charge.add (P:=Select.packet A i) wfC wfD
  obtain ⟨_,_,b,k⟩ := Charge.add (P:=Select.packet A i) wfD wfC
  exact lt_min ((necessary A i left right core stopD stopC h).trans_le a)
    ((necessary A i right left core stopC stopD k).trans_le b)

end
end CoastlineQ.Own.Cube.Block
#print axioms CoastlineQ.Own.Cube.Block.pass
#print axioms CoastlineQ.Own.Cube.Block.pass_iff
#print axioms CoastlineQ.Own.Cube.Block.necessary
#print axioms CoastlineQ.Own.Cube.Block.price
