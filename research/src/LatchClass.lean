import LatchType
import LatchSpeed

/-! The SAME visible test is now linked to the highest literal
ticket, not to an arbitrarily changed answer. This holds before
a solver or a clock is chosen. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

open Fence (source same graph Row panel)
def key (z : W) := stub (emit false z)
def critical (z : W) (y : Space) := y∈cube (Elevator.Middle.expand z) ∧
  ¬IsPreconnected (fibre false z y)
def split (z : W) := ¬IsPreconnected (cube (print false z))

theorem adjacent (m : ℕ) (u v : Fence.Data) :
    (¬∃ i, near (graph m u v) i) ↔ same m u v := by
  constructor
  · intro h i t
    by_contra n
    obtain ⟨j,k,e,f⟩ := Fence.position (u:=u) (v:=v) t (u i)
    obtain ⟨l,r⟩ := Fence.apex (u:=u) (v:=v) k (by rw [e,f]) (by rw [e,f];exact Ne.symm n) 0
    exact h ⟨_,Nat.pos_of_ne_zero k.1,j,r,l⟩
  rintro t ⟨i,k,b,l,r⟩
  rcases Fence.blocked t _ b k.ne' with e|e
  · exact Bool.false_ne_true (l.symm.trans e)
  exact Bool.false_ne_true (r.symm.trans e)

theorem key_fp : key∈FP := mem_FP_comp (compiler false) stub_fp
theorem universal (z : W) (d : Bool) : key z=stub (emit d z) := by
  simp only [key,stub,span,equal_length d]
theorem honest (w : W) (d : Bool) :
    candidate (emit d (board w)) (key (board w)) ∧
    ThreeSAT.Witness (emit d (board w)) (payload (key (board w))) ∧
    ¬∃ y, Spot.k15 (payload (key (board w))) y := by
  rw [universal _ d,entry,stub,Shape.decoded,Spot.copy_ok]
  exact ⟨Shape.accepted (low _ _ _),low _ _ _,by decide⟩

theorem signal_at (w : W) (d : Bool) :
    best (emit d (board w)) (key (board w)) ↔ Fence.equality (board w) := by
  rw [universal _ d,entry]
  exact (closed _ _ _).trans (adjacent _ _ _)

theorem global (z : W) : split z ↔ z∈Fence.problem := by
  by_cases t : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,t⟩
    let z := board w
    obtain ⟨e⟩ := full (source z) false z
    let h := e.trans (Seam.topology (source z) w).1.some
    rw [split,identified,Fence.answer,and_iff_right t]
    exact (Fence.criterion (u:=Fence.left z) (v:=Fence.right z)
      (show 0<Fence.width z from Nat.succ_pos _) ⟨h⟩).1
  simp [split,print,t,Fence.flat,Fence.answer]

theorem geometry (w : W) :
    let z := board w
    (∀ y, critical z y ↔ Fence.equality z ∧ y=0) ∧
    (ContractibleSpace ↥(cube (print false z)) ↔ ¬Fence.equality z) ∧
    ContractibleSpace ↥(cube (print true z)) ∧
    (∀ y∈cube (Elevator.Middle.expand z), ∀ d, (d=true ∨ y≠0) →
       ContractibleSpace ↥(fibre d z y)) := by
  let z := board w
  obtain ⟨e,a,s,u⟩ := Seam.topology (source z) w
  have t : 0<Fence.width z := Nat.succ_pos _
  have h (d) : Nonempty (↥(cube (print d z)) ≃ₕ ↥(Seam.space (source z) d w)) := by
    rw [show z=board w from rfl,identified]
    exact full _ _ _
  have p := Fence.criterion (u:=Fence.left z) (v:=Fence.right z) t
    ⟨(h false).some.trans e.some⟩
  have q := Fence.criterion (u:=Fence.left z) (v:=Fence.right z) t
    ⟨(at_point false w 0).some.trans s.some⟩
  have b (y) (l : y∈cube (Elevator.Middle.expand z)) d (v : d=true ∨ y≠0) :
      ContractibleSpace ↥(fibre d z y) :=
    (at_point d w y).some.contractibleSpace_iff.mpr (u _ l _ v)
  refine ⟨fun y => ?_,p.2,(h true).some.contractibleSpace_iff.mpr a,b⟩
  by_cases m : y=0
  · subst y
    exact (and_iff_right (Flags.zero_base w)).trans (q.1.trans (and_iff_left rfl).symm)
  refine iff_of_false (fun v => ?_) (fun v => m v.2)
  haveI := b y v.1 false (.inr m)
  exact v.2 (isPreconnected_iff_preconnectedSpace.mpr inferInstance)

theorem named (w : W) (d : Bool) :
    let z := board w
    (best (emit d z) (key z) ↔ critical z 0) ∧
    (key z=top z ↔ split z) ∧
    (split z ↔ Fence.chi (source z)≠1) := by
  let z := board w
  have q : split z ↔ Fence.equality z :=
    (global _).trans ((Fence.answer _).trans (and_iff_right (Flags.entry _)))
  have r : key z=top z ↔ best (emit d z) (key z) :=
    ⟨fun u => u.symm ▸ best_all _ _,fun u => (Thread.max_unique _).unique u (best_all _ _)⟩
  exact ⟨(signal_at w d).trans ((and_iff_left rfl).symm.trans ((geometry w).1 _).symm),
    r.trans ((signal_at w d).trans q.symm),
    q.trans (Fence.test (show 0<Fence.width z from Nat.succ_pos _) _ _).symm⟩
end
end KnotRoundTrip.Next.Latch
