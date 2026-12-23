import LatchBalance

/-! Ten actual positive tickets, with the switch low. Their
observed coordinates do not change. One more leading-bit winner
may sit strictly outside this sample. -/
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
open Spot.Ordered (sample)
def plain (z : W) (i : ℕ) := Seam.toggleAt 0 (sample z i)
def fixedName (z : W) (i : ℕ) := Shape.encode (span (emit false z)) (plain z i)
def seats (z : W) := (range 10).image (fixedName z)
def refresh (z : W) :=
  if top z∈seats z then seats z else insert (top z) ((seats z).erase (fixedName z 9))

theorem first_low (z : W) (i : ℕ) : Assignment.get (plain z i) 0=false := by cases i <;> rfl
theorem same_k (z : W) (i : ℕ) : ¬∃ v, Spot.k15 (plain z i) v := by
  rw [Spot.copy_ok];cases i <;> exact Ne.symm Bool.false_ne_true
theorem undo (z : W) (i : ℕ) :
    head (Assignment.get (plain z i))=Assignment.get (sample z i) := by
  funext j
  by_cases e : j=0
  · subst j;cases i <;> rfl
  rw [later _ (Nat.pos_of_ne_zero e)]
  exact Seam.other _ e

theorem observed (h : i<w.length+2) (G : Graph) (d : Bool) :
    ThreeSAT.Witness (text G d (board w)) (plain (board w) i) := by
  have u := (Inside.Channel.truth (Seam.typed _ _ _) _).mp (Seam.tickets G d h)
  rw [witness,logic,undo]
  refine ⟨?_,u.2,fun t => (Bool.false_ne_true ((first_low _ _).symm.trans t)).elim⟩
  rw [plain,Seam.same_length];exact le_trans u.1 (enough _ _ _)

theorem inject (z : W) : Function.Injective (fixedName z) := by
  intro i j h
  have e := congrArg payload h
  rw [fixedName,fixedName,Shape.decoded,Shape.decoded] at e
  exact Spot.Ordered.inject z ((Seam.twice _).injective e)
theorem number (z : W) : (seats z).card=10 := by
  rw [seats,card_image_of_injective _ (inject z),card_range]
theorem member (h : i<10) (z : W) : fixedName z i∈seats z :=
  mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩

theorem accepted (l : 8≤w.length) (d : Bool) {r : W} (h : r∈seats (board w)) :
    candidate (emit d (board w)) r := by
  obtain ⟨i,t,rfl⟩ := mem_image.mp h
  have := mem_range.mp t
  rw [fixedName,span,←equal_length d,entry]
  exact Shape.accepted (observed (by omega) _ _)
theorem inside_iff (w : W) :
    top (board w)∈seats (board w) ↔ split (board w) := by
  let z := board w
  rw [←characteristic (Flags.entry _)]
  constructor
  · rintro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have n : Assignment.get (payload (top z)) 0=false := by
      rw [←show fixedName z i=top z from e,fixedName,Shape.decoded,first_low]
    have m := best_all false (board w)
    rw [entry] at m
    rcases covers m with q|⟨i,t,q⟩
    · rw [key,entry,q]
    change Assignment.get (payload (top (board w))) 0=false at n
    rw [q,Shape.decoded,reads t] at n
    have b : option (Fence.source (board w)) (board w) i 0=true := decide_eq_true (.inl (by decide))
    exact (Bool.false_ne_true (n.symm.trans b)).elim
  intro e
  rw [←e]
  exact member (i:=0) (by decide) _

theorem refreshed (z : W) :
    (refresh z).card=10 ∧ top z∈refresh z ∧ ∀ a∈refresh z, a=top z ∨ a∈seats z := by
  rw [refresh];split
  · rename_i u
    exact ⟨number z,u,fun _ t => .inr t⟩
  rename_i h
  have p := card_erase_add_one (member (i:=9) (by decide) z)
  have q : top z∉(seats z).erase (fixedName z 9) := fun e => h (mem_of_mem_erase e)
  rw [card_insert_of_notMem q,p,number]
  exact ⟨rfl,mem_insert_self _ _,fun _ t => (mem_insert.mp t).imp_right mem_of_mem_erase⟩
end
end KnotRoundTrip.Next.Latch
