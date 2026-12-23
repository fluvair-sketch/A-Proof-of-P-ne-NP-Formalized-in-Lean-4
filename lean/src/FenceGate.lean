import FenceBest

/-! Match the exact price at every public board. The two directions
can read the current board and the address in full. Neither input
contains an old-board access path or an arm flag. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Finset
open scoped Classical
noncomputable section

open Spot.Free (board)
open Spot.Ordered (sample crown)
open Thread (candidate best ports Built Public allowed)
open Plain (price sound discarded)
open Shores (span)
open Register (Gate)
variable {g : W → W} {z x a : W} {d : Bool}

def name (z : W) (i : ℕ) := Shape.encode (span (emit false z)) (sample z i)
def exactGate : Gate := fun z a => decide (a=top z)
def attach (L : Language) : Gate := fun z a =>
  decide (a=top z ∨ (Flags.marked z ∧ z∈L ∧ a=name z 1))

theorem named (i : ℕ) : (fun z => name z i)∈FP :=
  Carrier.address_fp (compiler false) (Spot.Ordered.wires_fp i)

theorem public_exact : Public exactGate :=
  (Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP top_fp)).of_iff
    fun _ => decide_eq_true_iff.symm

theorem public_attached {L : Language} (p : L∈P) : Public (attach L) := by
  have h : FPPred (fun z => z∈L) := exists_decisionFn_of_mem_P p
  have t := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP top_fp)
  have u := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (named 1))
  exact (t.or ((Flags.test_fp.comp pairFst_mem_FP).and
    ((h.comp pairFst_mem_FP).and u))).of_iff fun _ => decide_eq_true_iff.symm

theorem selected (h : Flags.marked z) : top z=name z 0 := by
  rw [top,ite_eq_left h];rfl

theorem previous (h : Flags.marked z) (d : Bool) :
    ThreeSAT.Witness (emit d z) (sample z 1) ∧
    candidate (emit d z) (name z 1) ∧ name z 1≠top z := by
  obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,h⟩
  have p : ThreeSAT.Witness (emit d (board w)) (sample (board w) 1) := by
    rw [entry];exact Seam.tickets _ _ (by omega)
  refine ⟨p,?_,fun e => ?_⟩
  · rw [name,span,←equal_len d];exact Shape.accepted p
  rw [selected h] at e
  have t := congrArg Shores.payload e
  rw [name,name,Shape.decoded,Shape.decoded] at t
  exact Nat.one_ne_zero (Spot.Ordered.inject _ t)

theorem only (b : Built (emit d z) x) {a : W} (p : a∈ports (emit d z)) :
    Stars.live x a ↔ a≠top z := by
  have m := best_all d z
  rw [b.2.2 _ (b.2.1 a |>.mpr (Thread.allowed.mp p))]
  exact not_congr ⟨fun h => (Thread.max_unique _).unique h m,fun e => e.symm ▸ m⟩

theorem perfect (b : Built (emit d z) x) :
    sound (emit d z) x (exactGate z) ∧ price (emit d z) x (exactGate z)=1 := by
  apply (Plain.tight b _).mpr
  intro a _
  apply Bool.eq_iff_iff.mpr
  rw [Thread.marked,decide_eq_true_iff,Thread.missing b,exactGate,decide_eq_true_iff]
  exact ⟨fun e => e.symm ▸ best_all _ _,fun h => (Thread.max_unique _).unique h (best_all _ _)⟩

theorem one_more (b : Built (emit d z) x) (L : Language) :
    sound (emit d z) x (attach L z) ∧
    discarded (emit d z) x (attach L z)=(if Flags.marked z ∧ z∈L then {name z 1} else ∅) ∧
    price (emit d z) x (attach L z)=(if Flags.marked z ∧ z∈L then 3 else 1) := by
  have u : discarded (emit d z) x (attach L z)=(if Flags.marked z ∧ z∈L then {name z 1} else ∅) := by
    ext a
    rw [discarded,mem_filter,attach,decide_eq_true_iff]
    split
    · rename_i h
      rw [mem_singleton]
      obtain ⟨_,c,t⟩ := previous h.1 d
      refine ⟨fun k => k.2.1.resolve_left ((only b k.1).mp k.2.2) |>.2.2,?_⟩
      rintro rfl
      have p := Thread.allowed.mpr c.1
      exact ⟨p,.inr ⟨h.1,h.2,rfl⟩,(only b p).mpr t⟩
    rename_i h
    exact iff_of_false (fun k => by
      obtain ⟨l,r,_⟩ := k.2.1.resolve_left ((only b k.1).mp k.2.2)
      exact h ⟨l,r⟩) (notMem_empty _)
  refine ⟨fun a p f => (only b p).mpr fun e => of_decide_eq_false f (.inl e),u,?_⟩
  rw [Plain.amount b,u];split <;> simp

end
end KnotRoundTrip.Next.Fence
