import FoldTrial

/-! A uniform gate on ALL middle boards, without a promise and
without any time-dependent loss of past information. It refuses
a candidate only until it has checked a larger honest candidate.
The statutory anchor is a real candidate on both arms. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

variable {g : W → W} {D E : Gate}
def reliable (g : W → W) (d : Bool) (D : Gate) :=
  ∀ z, sound (emit d z) (g (emit d z)) (D z)
def exactAt (g : W → W) (d : Bool) (D : Gate) (z : W) :=
  let x := emit d z
  sound x (g x) (D z) ∧ price x (g x) (D z)=1 ∧ exactSecond x (g x) (D z)
def initial : Gate := Spot.choose anchor
def review : Gate := fun z a =>
  decide (candidate (emit true z) a ∧ ¬Thread.leading a (choose z))
def delay : Gate := fun z a => review z a || initial z a
def rejects (D : Gate) : Language := {z | D z (anchor z)=true}

theorem initial_fp : Public initial := Spot.public_choice anchor_fp
theorem review_fp : Public review := by
  have v := Thread.candidate_fp (mem_FP_comp pairFst_mem_FP (Expand.fast true)) pairSnd_mem_FP
  have t := Thread.leading_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP choose_fp)
  exact (v.and t.not).of_iff (fun _ => decide_eq_true_iff.symm)
theorem delay_fp : Public delay :=
  (review_fp.or initial_fp).of_iff (fun _ => Bool.or_eq_true_iff.symm)
theorem tests (p : Public D) : rejects D∈P := by
  have t := p.comp (mem_FP_pair id_mem_FP anchor_fp)
  exact FPPred.mem_P (t.of_iff fun _ => by rw [pairFst_pair,pairSnd_pair];rfl)

theorem matches_at (b : ∀ y, Built y (g y))
    (k : ∀ a, D z a=true ↔ Thread.best (emit d z) a) : exactAt g d D z := by
  let x := emit d z
  have p : Plain.matching x (g x) (D z) := by
    intro a _
    apply Bool.eq_iff_iff.mpr
    rw [Thread.marked,decide_eq_true_iff,Thread.missing (b _)]
    exact k a
  obtain ⟨u,v⟩ := (Plain.tight (b x) _).mpr p
  exact ⟨u,v,(Register.characterization _ _ _).mpr p⟩

theorem previous (b : ∀ y, Built y (g y)) (z : W) : exactAt g false initial z := by
  apply matches_at b
  intro a
  rw [initial,Spot.choose,decide_eq_true_iff]
  exact ⟨fun t => t.symm ▸ warm z,fun t => (Thread.max_unique _).unique t (warm z)⟩

theorem honest (b : ∀ y, Built y (g y)) : reliable g true review := by
  intro z a l p
  have m := Thread.allowed.mp l
  refine ((b _).2.2 _ (((b _).2.1 _).mpr m)).mpr fun t => ?_
  exact (of_decide_eq_false p) ⟨t.1,fun q => not_lt_of_ge (t.2 _ (selected z))
    ((Thread.leading_iff _ _ q.1).mp q)⟩
theorem safe_delay (b : ∀ y, Built y (g y)) : reliable g true delay :=
  fun z a l p => honest b z a l (Bool.or_eq_false_iff.mp p).1

theorem current (b : ∀ y, Built y (g y)) (h : Thread.best (emit true z) (choose z)) :
    exactAt g true review z := by
  apply matches_at b
  intro a
  rw [review,decide_eq_true_iff]
  constructor
  · rintro ⟨p,t⟩
    have m : choose z≤a := le_of_not_gt (mt (Thread.leading_iff _ _
      (p.1.trans h.1.1.symm)).mpr t)
    exact ⟨p,fun _ u => (h.2 _ u).trans m⟩
  intro k
  exact ⟨k.1,fun e => not_lt_of_ge (k.2 _ h.1) ((Thread.leading_iff _ _ e.1).mp e)⟩

theorem active (b : ∀ y, Built y (g y)) :
    Stars.live (g (emit true z)) (anchor z) ↔ trigger z := by
  have e := ((b _).2.1 _).mpr (valid_both true z).1
  exact ((b _).2.2 _ e).trans ((not_congr (cold z)).trans not_not)

theorem stale (b : ∀ y, Built y (g y)) (D : Gate) (z : W) :
    anchor z∈discarded (emit true z) (g (emit true z)) (D z) ↔ z∈rejects D ∧ trigger z :=
  Finset.mem_filter.trans ((and_iff_right (Thread.allowed.mpr (valid_both true z).1)).trans
    (and_congr_right fun _ => active b))

theorem answer (z : W) : z∈rejects review ↔ ¬improves z := by
  by_cases t : improves z
  · have k := (right z).mpr (fun _ => t)
    have m := valid_both true z
    have l := k.2 _ m
    have s : anchor z<choose z := lt_of_le_of_ne l ((different z).mpr t).symm
    exact iff_of_false (fun y => (of_decide_eq_true y).2
      ((Thread.leading_iff _ _ (m.1.trans k.1.1.symm)).mpr s)) (not_not.mpr t)
  refine iff_of_true (decide_eq_true ⟨valid_both _ _,fun k => ?_⟩) t
  have e := (Thread.leading_iff _ _ k.1).mp k
  rw [choose,ite_eq_right t] at e;exact lt_irrefl _ e

theorem high_cost (b : ∀ y, Built y (g y)) (v : reliable g false D)
    (h : trigger z) (e : D z (anchor z)=E z (anchor z)) :
    let x := emit true z
    ThreeSAT.Witness x (payload (anchor z)) ∧ anchor z∈discarded x (g x) (E z) ∧
    3≤price x (g x) (E z) := by
  have t := Plain.says_no (b _) ((Thread.missing (b _) _).mpr (warm z)) _ (v z)
  have k := (stale b E z).mpr ⟨e.symm.trans t,h⟩
  exact ⟨by rw [anchor,ite_eq_left h.1];exact (fixed h.1 true).2,k,
    (Turn.folded (d:=E z) (b _)).2.2.2.1.mpr ⟨_,k⟩⟩
end
end KnotRoundTrip.Next.Overall.Fold
