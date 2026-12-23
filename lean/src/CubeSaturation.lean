import OwnPortOrder

/-! Equality leaves no escape through interleaving.  The test word z need
only agree at the marked positions of the *surviving* slots.  At tight
capacity an arbitrary Boolean context may still read the whole word.
Whichever branch z selects, that branch is saturated again. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity CoastlineQ.Own.Port PNP.Replay
open scoped Classical
noncomputable section
abbrev W := List Bool
variable {E r h : ℕ} (b : Board E) (z : W)

def shadow (S : Finset (Slot E)) :=
  ∀ i ∈ S, z[b.site i]? = b.base[b.site i]?

theorem capacity (d : Dialogue Bool r h) (S : Finset (Slot E))
    (ok : ∀ i∈S, d.call (b.codes i).encode=b.row i) :
    S.card≤2^h*(r+1) := by
  simpa only [Fintype.card_bool] using Dialogue.capacity b (by simp) d S ok

theorem forced (d : Dialogue Bool r h) (S : Finset (Slot E))
    (eq : S.card=2^h*(r+1))
    (ok : ∀ i∈S, d.call (b.codes i).encode=b.row i)
    (quiet : shadow b z S) : ∃ i∈S, d.call z=b.row i := by
  induction d generalizing S with
  | @stop r h ans =>
    obtain ⟨i,u⟩ := Finset.card_pos.mp (show 0<S.card by rw [eq]; positivity)
    exact ⟨i,u,ok i u⟩
  | @read r h k next ih =>
    let A := S.filter (fun i => b.site i≠k)
    have tail (i : Slot E) (hi : i∈A) :
        (next b.base[k]?).call (b.codes i).encode=b.row i := by
      obtain ⟨e,ne⟩ := Finset.mem_filter.mp hi
      have o := ok i e
      rw [Dialogue.call,Dialogue.run,(b.single i).2.2.2 k (Ne.symm ne)] at o
      exact o
    have room := capacity b (next b.base[k]?) A tail
    have removed := Finset.card_filter_add_card_filter_not
      (s:=S) (p:=fun i => b.site i≠k)
    have few : (S.filter (fun i => ¬ b.site i≠k)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro i u j v
      exact b.sites ((not_not.mp (Finset.mem_filter.mp u).2).trans
        (not_not.mp (Finset.mem_filter.mp v).2).symm)
    have pos := Nat.two_pow_pos h
    rw [Nat.mul_succ] at eq
    change A.card + _ = _ at removed
    have count : A.card=2^h*(r+1) := by omega
    obtain ⟨i,u⟩ := Finset.card_pos.mp
      (show 0<(S.filter (fun i => ¬ b.site i≠k)).card by omega)
    obtain ⟨iS,x⟩ := Finset.mem_filter.mp u
    have read : z[k]?=b.base[k]? := (not_not.mp x) ▸ quiet i iS
    obtain ⟨j,v,hit⟩ := ih b.base[k]? A count tail
      (fun a t => quiet a (Finset.mem_filter.mp t).1)
    refine ⟨j,(Finset.mem_filter.mp v).1,?_⟩
    rw [Dialogue.call,Dialogue.run,read]
    exact hit
  | @ask r h ctx next ih =>
    have chosen : (b.arm S ctx (ctx z)).card=2^h*(r+1) :=
      (b.order S (.ask ctx next) eq ok (ctx z)).1
    have tail (i : Slot E) (hi : i∈b.arm S ctx (ctx z)) :
        (next (ctx z)).call (b.codes i).encode=b.row i := by
      obtain ⟨m,g⟩ := Finset.mem_filter.mp hi
      rw [←g]
      exact ok i m
    obtain ⟨i,v,hit⟩ := ih (ctx z) _ chosen tail
      (fun i e => quiet i (Finset.mem_filter.mp e).1)
    exact ⟨i,(Finset.mem_filter.mp v).1,hit⟩

theorem strict (d : Dialogue Bool r h) (S : Finset (Slot E))
    (ok : ∀ i∈S, d.call (b.codes i).encode=b.row i)
    (quiet : shadow b z S)
    (out : ∀ i∈S, d.call z≠b.row i) : S.card < 2^h*(r+1) := by
  refine lt_of_le_of_ne (capacity b d S ok) fun eq => ?_
  obtain ⟨i,g,u⟩ := forced b z d S eq ok quiet
  exact out _ g u

theorem base (d : Dialogue Bool r h)
    (eq : 2^E=2^h*(r+1)) (ok : ∀ i, d.call (b.codes i).encode=b.row i) :
    ∃ i, d.call b.base=b.row i := by
  obtain ⟨i,_,hit⟩ := forced b b.base d Finset.univ
    (by simpa only [Finset.card_univ,Slot,Fintype.card_fin] using eq)
    (fun i _ => ok i) (fun _ _ => rfl)
  exact ⟨i,hit⟩

end
end KnotRoundTrip.Next.Saturation
