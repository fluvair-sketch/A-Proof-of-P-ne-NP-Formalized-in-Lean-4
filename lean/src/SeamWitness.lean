import SeamEarlier

/-! The marker forces every low witness to reach the changed
position. Thus no word is lost because a short assignment would
use the default false value. The recoding fixes every high word. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

abbrev proofAt (G : Graph) (d : Bool) (z v : W) := ThreeSAT.Witness (text G d z) v

theorem certificate (G : Graph) (d : Bool) (z v : W) :
    proofAt G d z v ↔ v.length≤width (formula G d z) ∧
    CNF.evalTotal (Assignment.get v) (Flags.formula G true z)=true ∧
    controls G d z (Assignment.get v) := by
  rw [proofAt,text,Inside.Channel.truth (typed _ _ _),←CNF.evalTotal_get_internal,logic]
  rfl

theorem forced (h : proofAt G d z v) (k : Spot.wire v=false) :
    post G z<v.length ∧ Assignment.get v (post G z)=d := by
  have u := ((certificate _ _ _ _).mp h).2.2.1 k
  refine ⟨?_,u.1⟩
  by_contra! e
  have l : Assignment.get v (endAt G z)=false := Assignment.get_of_length_le (e.trans (Nat.le_succ _))
  exact Bool.false_ne_true (l.symm.trans u.2)

theorem transformed (h : proofAt G d z v) :
    proofAt G (!d) z (rewriteWord G z v) := by
  obtain ⟨l,p,q⟩ := (certificate _ _ _ _).mp h
  have f := preserves G z v
  rw [certificate,length]
  refine ⟨?_,(previous f).mpr p,?_,?_⟩
  · have e : width (formula G (!d) z)=width (formula G d z) :=
      congrArg (·+1) ((identical G (!d) z).trans (identical G d z).symm)
    rwa [e]
  · intro e
    have k : Spot.wire v=false := (signal G z v).symm.trans e
    have m := forced h k
    rw [rewriteWord,k,ite_eq_right Bool.false_ne_true,get_at m.1,m.2,
      other v (show endAt G z≠post G z from Nat.succ_ne_self _)]
    exact ⟨rfl,(q.1 k).2⟩
  intro b
  have t : Spot.wire v=true := (signal G z v).symm.trans b
  rw [rewriteWord,ite_eq_left t];exact q.2 t

theorem bijective (G : Graph) (d : Bool) (z v : W) :
    proofAt G d z v ↔ proofAt G (!d) z (rewriteWord G z v) := by
  refine ⟨transformed,fun h => ?_⟩
  have p := transformed h
  rwa [Bool.not_not,reverse G z v] at p

theorem empty_tail (a : TotalAssignment) (p : ∀ i, Flags.startAt z≤ i → a i=false)
    (G : Graph) : emptyAt G z a := by
  intro i l
  exact ⟨p _ (Nat.le_add_right _ _),p _ (by simp [wire];omega)⟩

theorem tickets (G : Graph) (d : Bool) (h : i<w.length+2) :
    proofAt G d (board w) (Spot.Ordered.sample (board w) i) := by
  let z := board w
  let v := Spot.Ordered.sample z i
  have s := (Inside.Channel.truth (Flags.typed _ _ _) _).mp (Flags.tickets G true h)
  have u : v.length≤Flags.startAt z := by
    cases i with
    | zero => exact (Flags.before G _).1.le
    | succ i =>
      have t : Spot.Ordered.site z i<Spot.cut z :=
        (Spot.Ordered.used (w:=w) (i:=i) (by omega)).2.1
      change (Spot.Ordered.single z i).length≤Flags.startAt z
      rw [Spot.Ordered.length_single,Flags.startAt,Spot.spare];omega
  have high : Assignment.get v 2=true := Spot.Ordered.high_all _ _
  rw [certificate]
  refine ⟨?_,s.2,(fun e => (Bool.false_ne_true (e.symm.trans high)).elim),fun _ _ =>
    empty_tail _ (fun _ k => Assignment.get_of_length_le (u.trans k)) _⟩
  unfold width formula
  rw [CNF.encode_append,List.length_append];exact s.1.trans (by omega)

end
end KnotRoundTrip.Next.Seam
