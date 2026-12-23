import MotionProof
import LeafAction

/-! Return to the caller's original program. On the specified
positive-negative pair either an honest ticket has been discarded,
or its actual decision procedure MUST pass this joint cut at a real
transition. This theorem works even with an unbounded running time. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

open Motion (cutAt compatible Common)

def revise (D : Gate) : Language := (rejects D)ᶜ
theorem public_test {D : Gate} (p : Public D) : revise D∈P := P_compl (tests p)
theorem input (D : Gate) (u v : W) (d : Bool) :
    exhibit u v d∈revise D ↔ gateWord u v d∈accepts D := by
  rw [answer_at]
  change (¬D (exhibit u v d) (anchor (exhibit u v d))=true) ↔ _
  rw [same_address];simp

def broke (M : TM k) (S : Set W) (x : W) (t : ℕ) :=
  ambiguous (compatible M S x t) ∧ ¬ambiguous (compatible M S x (t+1))

theorem diagonal (M : TM k) (h : canonical z) (e : cutAt M z (stop z) n) :
    broke M Row.legal z n ↔ z∈decision M := by
  obtain ⟨a,b⟩ := Motion.exact_intersection M M Row.legal (spatial h).1 e
  have p := (canonical_iff _).mp h
  rw [broke,a,b]
  exact ((and_iff_right p.1).trans (and_iff_right p.2)).symm

theorem full (M : TM k) (u v : W)
    (r : cutAt M (exhibit u v false) (place (stem u v).length) n) :
    broke M Row.legal (exhibit u v false) n ↔ u∈SAT.language ∧ v∉SAT.language := by
  have e : cutAt M (exhibit u v false) (stop (exhibit u v false)) n := by
    rw [stop,stride,exhibit,count_at,Nat.add_sub_cancel];exact r
  exact (diagonal M (natural _ _ _) e).trans (Leaf.actual _ _ _)

structure Break (M : TM k) (u v : W) (t : ℕ) : Prop where
  genuine : Common M (exhibit u v false) (exhibit u v true) (place (stem u v).length) t
  unambiguous : broke M Row.legal (exhibit u v false) t
  sameAddress : anchor (exhibit u v true)=anchor (exhibit u v false)
  leftCold : Thread.best (emit true (exhibit u v false)) (shared u v)
  rightCold : ¬Thread.best (emit true (exhibit u v true)) (shared u v)
  topological : ¬phase (exhibit u v false) ∧ phase (exhibit u v true)

variable {g : W → W} {D : Gate} {M : TM k}

theorem junction (b : ∀ x, Built x (g x)) (s : reliable g true D)
    (h : u∈SAT.language) (f : v∉SAT.language) (w : ¬lost g D u v)
    (M : TM k) (r : Motion.contains M (revise D)) :
    ∃ t, Break M u v t := by
  have p (d) : d=true ↔ exhibit u v d∈revise D :=
    (changes b s h f w d).trans (input _ _ _ _).symm
  have c : Cache.Cut (exhibit u v false) (exhibit u v true) (place (stem u v).length) := first_bit _
  obtain ⟨t,q⟩ := Motion.compulsory_read M r c (mt (p false).mpr Bool.false_ne_true)
    ((p true).mp rfl)
  refine ⟨t,q,(full M u v q.left).mpr ⟨h,f⟩,same_address u v true,?_,?_,?_⟩
  · exact (votes u v false true).2.2.mpr (by simp [f])
  · exact fun l => (votes u v true true).2.2.mp l ⟨rfl,h,.inl rfl⟩
  rw [meanings,meanings];simp [h,f]

theorem every (b : ∀ x, Built x (g x)) (s : reliable g true D)
    (M : TM k) (r : Motion.contains M (revise D)) (e : exhibit u v false∈decision M) :
    wrong g D u v ∨ (¬lost g D u v ∧ ∃ t, Break M u v t) := by
  obtain ⟨h,f⟩ := (Leaf.actual M u v).mp e
  by_cases w : lost g D u v
  · exact .inl (certifies b w)
  exact .inr ⟨w,junction b s h f w M r⟩

theorem addressed (b : ∀ x, Built x (g x)) (s : reliable g true D)
    (M : TM k) (r : Motion.contains M (accepts D)) (h : u∈SAT.language) (f : v∉SAT.language) :
    wrong g D u v ∨ ∃ t, Common M (gateWord u v false) (gateWord u v true) (spot u v) t := by
  by_cases w : lost g D u v
  · exact .inl (certifies b w)
  have p := changes b s h f w
  exact .inr (Motion.compulsory_read M r (cut_at u v) (mt (p false).mpr Bool.false_ne_true)
    ((p true).mp rfl))
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
