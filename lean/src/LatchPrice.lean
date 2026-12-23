import LatchClass

/-! The gate query is issued at one fixed positive certificate.
An incorrect answer is *literally* an extra discarded live address
in the old price, not an assigned winding. We can also keep only this
error and repair all others unconditionally on this P control. -/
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
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Fence (Row panel)
variable {g : W → W} {D : Gate} {m : ℕ} {u v' : Row m}

def query (D : Gate) : Language := {z | D z (key z)=true}
def problem (D : Gate) : Language := {z | Flags.marked z ∧ z∈query D}
def reliable (g : W → W) (D : Gate) :=
  ∀ d z, sound (emit d z) (g (emit d z)) (D z)
def missed (D : Gate) (z : W) := z∈problem D ∧ ¬split z
def exactGate := Spot.choose top
def repair (D : Gate) : Gate := fun z a =>
  decide (a=top z ∨ (z∈problem D ∧ a=key z))

theorem query_fp (p : Public D) : query D∈P := by
  apply FPPred.mem_P
  refine (p.comp (mem_FP_pair id_mem_FP key_fp)).of_iff fun z => ?_
  rw [pairFst_pair,pairSnd_pair];rfl
theorem problem_fp (p : Public D) : problem D∈P :=
  FPPred.mem_P (Flags.test_fp.and (exists_decisionFn_of_mem_P (query_fp p)))
theorem perfect_fp : Public exactGate := Spot.public_choice top_fp
theorem public_repair (p : Public D) : Public (repair D) := by
  have t : FPPred (fun z => z∈problem D) := exists_decisionFn_of_mem_P (problem_fp p)
  have a := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP top_fp)
  have b := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP key_fp)
  exact (a.or ((t.comp pairFst_mem_FP).and b)).of_iff fun _ => decide_eq_true_iff.symm

theorem port (h : Flags.marked z) (d : Bool) :
    key z∈ports (emit d z) ∧ candidate (emit d z) (key z) ∧
    ThreeSAT.Witness (emit d z) (payload (key z)) ∧ ¬∃ t, Spot.k15 (payload (key z)) t := by
  obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,h⟩
  exact ⟨Thread.allowed.mpr (honest w d).1.1,honest w d⟩
theorem characteristic (h : Flags.marked z) : key z=top z ↔ split z := by
  obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,h⟩
  exact (named w false).2.1

theorem only (b : Built (emit d z) x) (k : v∈ports (emit d z)) :
    Stars.live x v ↔ v≠top z := by
  have m := best_all d z
  rw [b.2.2 _ ((b.2.1 _).mpr (Thread.allowed.mp k))]
  exact not_congr ⟨fun u => (Thread.max_unique _).unique u m,fun e => e.symm ▸ m⟩

theorem obliged (b : ∀ y, Built y (g y)) (s : reliable g D) (p : split z) : z∈problem D := by
  have h := ((Fence.answer _).mp ((global _).mp p)).1
  refine ⟨h,?_⟩
  have q := (characteristic h).mpr p
  exact Plain.says_no (b _) ((Thread.missing (b _) _).mpr (q.symm ▸ best_all false z)) _ (s false z)

theorem mistake (b : Built (emit d z) x) (h : Flags.marked z) :
    missed D z ↔ key z∈discarded (emit d z) x (D z) := by
  have k := (port h d).1
  rw [missed,discarded,Finset.mem_filter,and_iff_right k,only b k,Ne,characteristic h]
  exact and_congr_left fun _ => and_iff_right h

theorem perfect (b : Built (emit d z) x) :
    sound (emit d z) x (exactGate z) ∧ price (emit d z) x (exactGate z)=1 ∧
    exactSecond (emit d z) x (exactGate z) := by
  have u : Plain.matching (emit d z) x (exactGate z) := by
    intro a _
    rw [exactGate,Spot.choose,Thread.marked]
    exact decide_eq_decide.mpr ((Thread.singleton b ((Thread.missing b _).mpr (best_all _ _)) _).symm)
  obtain ⟨p,q⟩ := (Plain.tight b _).mpr u
  exact ⟨p,q,(Register.characterization _ _ _).mpr u⟩

theorem pin (b : Built (emit d z) x) (D : Gate) :
    sound (emit d z) x (repair D z) ∧
    discarded (emit d z) x (repair D z)=(if missed D z then {key z} else ∅) ∧
    price (emit d z) x (repair D z)=(if missed D z then 3 else 1) := by
  have q : discarded (emit d z) x (repair D z)=(if missed D z then {key z} else ∅) := by
    ext a
    rw [discarded,Finset.mem_filter,repair,decide_eq_true_iff]
    split
    · rename_i y
      rw [Finset.mem_singleton]
      refine ⟨fun k => (k.2.1.resolve_left ((only b k.1).mp k.2.2)).2,?_⟩
      rintro rfl
      have t := (port y.1.1 d).1
      exact ⟨t,.inr ⟨y.1,rfl⟩,(only b t).mpr (mt (characteristic y.1.1).mp y.2)⟩
    rename_i y
    refine iff_of_false (fun k => ?_) (Finset.notMem_empty _)
    have u := (only b k.1).mp k.2.2
    obtain ⟨m,rfl⟩ := k.2.1.resolve_left u
    exact y ⟨m,mt (characteristic m.1).mpr u⟩
  refine ⟨fun a p f => (only b p).mpr fun e => of_decide_eq_false f (.inl e),q,?_⟩
  rw [Plain.amount b,q];split <;> simp

theorem kept (b : ∀ y, Built y (g y)) (s : reliable g D) (h : Flags.marked z) :
    repair D z (key z)=D z (key z) := by
  apply Bool.eq_iff_iff.mpr
  rw [repair,decide_eq_true_iff,characteristic h,and_iff_left rfl]
  exact ⟨fun u => (u.elim (obliged b s) id).2,fun p => .inr ⟨h,p⟩⟩

theorem no_error (b : ∀ y, Built y (g y)) (s : reliable g D) :
    (∀ z, ¬missed D z) ↔ problem D=Fence.problem := by
  constructor
  · intro t
    ext z
    rw [←global]
    exact ⟨fun m => Classical.byContradiction (fun n => t z ⟨m,n⟩),obliged b s⟩
  intro h z p
  exact p.2 ((global _).mpr (h ▸ p.1))
end
end KnotRoundTrip.Next.Latch
