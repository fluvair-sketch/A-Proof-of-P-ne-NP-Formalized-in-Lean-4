import TurnThreshold

/-! Same board, same program, three distinct observables:
(1) exponential full rank; (2) one turn for the difference;
(3) zero winding from the actual unpaid coordinates when answered.
A mathematically constructed full braid is not a chronological
obligation of the underlying solver. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

open Spot.Ordered (perm crown reply center family Data)
open Spot.Free (board)
open Positive.Lap (RunsOn missed precision ledger fullPrice in_losses miss)
open SlotSpace (fullGate returnMap beta blocked)
open Coherence.High (delta clear strand)
open Spot.Ordered.Screen (advance angular)
open Tickets (rank)

theorem transport (z : W) :
    rank (code false z)=rank (code true z) := by
  have n (x : W) : x∉Positive.Lap.solved Positive.self :=
    mt (Positive.self_test _ _).mp (Positive.Lap.outside _)
  have q (d : Bool) (a : W) : a∈Positive.Lap.losses Positive.self (code d z) →
      perm a∈Positive.Lap.losses Positive.self (code (!d) z) := by
    rw [in_losses,in_losses,miss,miss]
    exact fun p => ⟨(Spot.Ordered.probe d z a).mp p.1,n _⟩
  apply card_bij (fun a _ => perm a)
  · exact q false
  · exact fun a _ b _ e => Spot.Ordered.invol.injective e
  exact fun a t => ⟨_,q true a t,Spot.Ordered.invol _⟩

theorem control :
    RunsOn family (reply crown) ∧ center crown∈FP ∧
    (∀ d, (fun z => read (code d (pairFst z)) (pairSnd z))∈FP) ∧
    (∀ f∈FP, ∀ m, ∃ w : W, m≤w.length ∧ 8≤w.length ∧
       ∀ d, ¬presents w d (f (board w)) ∧ ¬printed w d (f (board w))) ∧
    ∃ G∈FP, ∃ C∈FP, ∀ w : W, 8≤w.length →
      let z := board w
      rank (source w false)=rank (source w true) ∧
      (∃! y, Spot.Ordered.bad z y) ∧
      ∀ d, let x := source w d
           Data G C z d ∧ 2^(x.length+3)≤rank x ∧
           advance (delta w ∘ motion w x) (angular (2*(rank x:ℤ))) ∧
           (∀ t, clear w (motion w x t)) ∧ gap (delta w ∘ motion w x) (1/2) ∧
           B2.exp (defect fullGate x (C x) true)=2 ∧
           B2.exp (defect fullGate x (C x) false)=0 ∧
           balance (reply crown) x=0 := by
  obtain ⟨_,_,r,p,g,a,c,b,u,v,s⟩ := Spot.Ordered.single_board
  refine ⟨r,p,direct,impossible,g,a,c,b,fun w l => ?_⟩
  let z := board w
  obtain ⟨y,_,_,e,_⟩ := s w l
  refine ⟨transport _,e,fun d => ?_⟩
  let x := source w d
  have t := whole_turns l x
  have k := actual_gap (D:=fullGate) (v x) (u x) (SlotSpace.all_sound _ _)
  refine ⟨y d,(Tickets.magnitude _).mpr (big w d).2,t.2.2.1,t.1,
    fun i => (actual l _ _ i).1,k.1,k.2.1,(dichotomy _ _).1.mpr ?_⟩
  intro h
  obtain ⟨yes,missedAt⟩ := (Positive.Lap.missed_iff _ x).mp h
  exact missedAt (r.2.1.2 x ⟨w,d,rfl⟩ _ ((Positive.Lap.probe_yes _).mpr yes)).1

theorem compatible (e : P=NP) :
    ∃ C∈FP, ∃ (s : PNP.Weaving.Supply) (f : W → W), RunsOn (fun _ => True) f ∧
      realizes f (fun _ => []) ∧ ∀ x,
        let u := LapPrice.joint s (ledger f x)
        let q := precision x
        let L := Reverse.slots fullGate x (C x) true false
        let R := returnMap x (C x)
        u.precise q ∧ u.first.price q=fullPrice x ∧ u.second.price q=0 ∧
        u.charge q=fullPrice x ∧ (∃! a, blocked L R a) ∧ beta R=rank x ∧
        B2.exp (defect fullGate x (C x) true)=2 ∧ balance f x=0 ∧
        (x∈SAT3 → 2^(x.length+3)≤rank x) := by
  obtain ⟨c,p,v⟩ := Positive.build
  obtain ⟨g,_,b⟩ := Thread.build
  obtain ⟨_,s,f,t,h⟩ := SlotSpace.under v b e
  refine ⟨c,p,s,f,t,(full t).2,fun x => ?_⟩
  obtain ⟨a,l,k,j,_,w⟩ := h x
  have d := actual_gap (D:=fullGate) (v x) (b x) (SlotSpace.all_sound _ _)
  exact ⟨a,l,k,j,w,Tickets.exact (v x),d.1,(full t).1 x,(Tickets.magnitude _).mpr⟩

end
end KnotRoundTrip.Next.Turns
