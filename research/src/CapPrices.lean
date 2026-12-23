import CapProjection
import CapRank

/-! Soundness and the complete set of discarded addresses are
unchanged under the one-symbol control, for every gate on the
common P input. No computational premise is needed. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}

open Thread (ports)
variable {t : W}

theorem ports_eq (z : W) (d : Bool) : ports (emit d z)=ports (Expand.emit d z) := by
  ext u;rw [Thread.allowed,Thread.allowed,span_eq]
theorem observed_live (p : Built (emit d z) y) (h : Built (Expand.emit d z) t)
    (a : W) (s : a∈ports (emit d z)) : Stars.live y a ↔ Stars.live t a := by
  have r := (p.2.1 _).mpr (Thread.allowed.mp s)
  rw [ports_eq] at s
  have e := (h.2.1 _).mpr (Thread.allowed.mp s)
  exact (p.2.2 _ r).trans ((not_congr (greatest _ _ _)).trans (h.2.2 _ e).symm)

theorem account (p : Built (emit d z) y) (h : Built (Expand.emit d z) t) (D : W → Bool) :
    (sound (emit d z) y D ↔ sound (Expand.emit d z) t D) ∧
    discarded (emit d z) y D=discarded (Expand.emit d z) t D ∧
    price (emit d z) y D=price (Expand.emit d z) t D ∧
    (Register.exactSecond (emit d z) y D ↔ Register.exactSecond (Expand.emit d z) t D) := by
  have f : sound (emit d z) y D ↔ sound (Expand.emit d z) t D := by
    rw [sound,sound,←ports_eq]
    exact forall_congr' fun a => forall_congr' fun s => imp_congr_right fun _ => observed_live p h a s
  have r : discarded (emit d z) y D=discarded (Expand.emit d z) t D := by
    ext a
    rw [discarded,discarded,Finset.mem_filter,Finset.mem_filter,←ports_eq]
    exact and_congr_right fun s => and_congr_right fun _ => observed_live p h a s
  have v : price (emit d z) y D=price (Expand.emit d z) t D := by
    rw [Plain.amount p,Plain.amount h,r]
  refine ⟨f,r,v,?_⟩
  rw [Register.characterization,Register.characterization,←Plain.tight p,←Plain.tight h,f,v]

theorem k15 (l : z∈Fold.Row.legal) (c : clean z) (u : Thread.best (emit true z) w) :
    (¬∃ v, Fold.Leaf.probe z (payload w) v) ↔ Fold.Leaf.phase z :=
  Fold.Leaf.k15 l c ((greatest _ _ _).mp u)

theorem charges (p : Built (emit d z) y) (h : Built (Expand.emit d z) t)
    (D : W → Bool) (s : sound (Expand.emit d z) t D) :
    Top.signed (emit d z) y D=Top.signed (Expand.emit d z) t D ∧
    Top.loop (emit d z) y D=Top.loop (Expand.emit d z) t D := by
  have v := account p h D
  have a := Top.pair p (v.1.mpr s)
  have b := Top.pair h s
  rw [a.1,b.1,a.2.1,b.2.1,v.2.1];exact ⟨rfl,rfl⟩
end
end KnotRoundTrip.Next.Overall.Cap
