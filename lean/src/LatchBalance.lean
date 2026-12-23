import LatchResult

/-! Detect omission of the true maximum in an arbitrary sample.
The strict 20/20 observed after a sample goes stale is distinct
from a 20/20 weak comparison. No soundness premise in the identity. -/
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

open Finset
open Register (Gate)
open Plain (price sound)
open Reverse (slots norm firstSet lastSet)
variable {D : Gate} {y r : W}

theorem includes_max (b : Built x y) (h : best x r) (D : Gate) :
    sound x y (D x) ↔ D x r=true := by
  refine ⟨fun s => Plain.says_no b ((Thread.missing b _).mpr h) _ s,?_⟩
  intro t v p u
  refine (b.2.2 _ ((b.2.1 _).mpr (Thread.allowed.mp p))).mpr fun e => ?_
  rw [(Thread.max_unique x).unique e h,t] at u;contradiction

theorem counts (c : Positive.compiled x z) (D : Gate) :
    (slots D x z true false).card=2*(firstSet D x).card ∧
    (slots D x z true true).card=(firstSet D x).card+(lastSet D x).card ∧
    ∀ t, (slots D x z false t).card=2*(firstSet D x).card := by
  have m : slots D x z true true=
      ((firstSet D x) ×ˢ ({false} : Finset Bool))∪((lastSet D x) ×ˢ ({true} : Finset Bool)) := by
    ext ⟨a,k⟩
    rw [Reverse.tag_record c]
    cases k
    · have e : (a∈firstSet D x ↔ Reverse.track D x a true false) := by
        rw [←Reverse.base_tag D x true,Reverse.tags,mem_filter]
        exact and_iff_right_of_imp (fun ⟨_,p,_⟩ => Thread.allowed.mpr p.1.2.1)
      simp [e]
    simp [Reverse.last_mem,Reverse.returned]
  have q : Disjoint ((firstSet D x) ×ˢ ({false} : Finset Bool))
      ((lastSet D x) ×ˢ ({true} : Finset Bool)) := by
    rw [disjoint_left]
    rintro ⟨a,l⟩ t v
    simp at t v
    exact Bool.false_ne_true (t.2.symm.trans v.2)
  rw [m,card_union_of_disjoint q,card_product,card_product,card_singleton,card_singleton,mul_one,mul_one]
  refine ⟨?_,rfl,fun t => ?_⟩ <;>
    rw [Reverse.ordinary c _ _ _ rfl,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]

theorem balance (c : Positive.compiled x z) (b : Built x y) (h : best x r) (D : Gate) :
    let before := (slots D x z true false).card
    let after := (slots D x z true true).card
    let e := if D x r then 1 else 0
    before=after+e ∧
    price x y (norm D x)+e=after+1 ∧
    (before=after ↔ ¬sound x y (D x)) ∧
    (before=after+1 ↔ sound x y (D x)) := by
  obtain ⟨l,m,_⟩ := counts c D
  have u : lastSet D x=(firstSet D x).erase r := by
    ext a
    have v : best x a ↔ a=r := ⟨fun t => (Thread.max_unique _).unique t h,fun e => e.symm ▸ h⟩
    rw [Reverse.last_mem,Reverse.active,mem_erase,Reverse.first_mem,v,and_comm]
  have p : r∈firstSet D x ↔ D x r=true :=
    Reverse.first_mem.trans (and_iff_left h.1)
  dsimp only
  rw [Plain.amount b,←Reverse.agreement b,includes_max b h]
  cases e : D x r
  · rw [erase_eq_of_notMem (mt p.mp (by simp [e]))] at u
    have a := congrArg card u
    simp [a,l,m];omega
  have a := card_erase_add_one (p.mpr e)
  rw [←u] at a
  simp [l,m]
  all_goals omega
end
end KnotRoundTrip.Next.Latch
