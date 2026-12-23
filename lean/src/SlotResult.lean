import SlotLedger
import SlotPrecision

/-! The real ten records, the unique exception, and the original
two-bill replay. The controlled ten-address gate and the gate
containing every candidate have distinct cycle ranks. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Reverse (slots firstSet)
open Register (Gate)
open Thread (Public Built best)
open Plain (sound)
open Spot.Ordered (code name atZ gate crown)
open BarrierRoundTrip.Positive.Lap (precision ledger solved fullPrice RunsOn)
open PNP.ArithmeticTransfer (Joint)
variable {C G : W → W} {D : Gate} {w : W}

def direct : Gate := fun z a => decide (a≠name z 0)
theorem quick : Public direct :=
  (Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP
    (Spot.Ordered.names_fp 0))).not.of_iff (fun _ => decide_eq_true_iff.symm)

structure Ten (G C : W → W) (z : W) (d : Bool) : Prop where
  actual : Spot.Ordered.Data G C z d
  dropped : Dropped (slots (atZ 9 z) (code d z) (C (code d z)) true false)
      (slots (atZ 9 z) (code d z) (C (code d z)) true true) (name z 0)
  left : beta (slots (atZ 9 z) (code d z) (C (code d z)) true false)=10
  right : beta (slots (atZ 9 z) (code d z) (C (code d z)) true true)=9
  weak : ∀ s, beta (slots (atZ 9 z) (code d z) (C (code d z)) false s)=10
  pull : ∀ a∈firstSet (atZ 9 z) (code d z),
    retracts (arcs (slots (atZ 9 z) (code d z) (C (code d z)) true false) a)
      (arcs (slots (atZ 9 z) (code d z) (C (code d z)) true true) a) (map (direct z a))

private theorem rank_ten {L R : Slots} (e : beta L=beta R+1) (v : L.card=2*beta L)
    (m : L.card=19+1) : beta L=10 ∧ beta R=9 := by omega

private theorem plainTen {x z y h : W} (c : Positive.compiled x y)
    (b : Built x z) (s : sound x z (D x)) (p : best x h)
    (a : (slots D x y true false).card=19+1) :
    let L := slots D x y true false
    let R := slots D x y true true
    Dropped L R h ∧ beta L=10 ∧ beta R=9 ∧ (∀ j, beta (slots D x y false j)=10) ∧
    ∀ u∈firstSet D x, retracts (arcs L u) (arcs R u) (map (decide (u≠h))) := by
  have q := loss c b s p
  have v := valuation c b s
  obtain ⟨r,m⟩ := rank_ten q.rank v.2.2.2.2.2.1 a
  refine ⟨q,r,m,fun j => ?_,fun u t => ?_⟩
  · rw [v.2.2.2.2.1 j];exact r
  apply (choice c D u t _).mpr
  rw [decide_eq_true_eq]
  exact not_congr ⟨fun k => k.symm ▸ p,fun e => (Thread.max_unique x).unique e p⟩

private theorem at_gate (x z : W) : atZ 9 z x=gate 9 z := rfl

theorem ten (c : ∀ x, Positive.compiled x (C x))
    (b : ∀ x, Built x (G x)) (p : 8≤w.length) (d : Bool) : Ten G C (Spot.Free.board w) d := by
  let z := Spot.Free.board w
  let x := code d z
  have f : Spot.Ordered.Data G C z d := Spot.Ordered.certify b c p d
  have s : sound x (G x) (atZ 9 z x) := by rw [at_gate];exact f.reliable
  have v := plainTen (D:=atZ 9 z) (h:=name z 0) (c x) (b x) s f.maximum f.twenty.left
  exact ⟨f,v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩

theorem real_family :
    Public direct ∧ RunsOn Spot.Ordered.family (Spot.Ordered.reply crown) ∧
    ∃ G∈FP, ∃ C∈FP, ∀ w : W, 8≤w.length →
      let z := Spot.Free.board w
      (∀ d, Ten G C z d) ∧
      ∀ d, let x := code d z
           let u := slots (atZ 9 z) x (C x) true false
           let v := slots (atZ 9 z) x (C x) true true
           (∀ a, blocked u v a ↔ a=name z 0) ∧
           Nonempty (cycles ℤ u ≃ₗ[ℤ] ℤ × cycles ℤ v) := by
  obtain ⟨_,_,r,_,g,k,c,v,b,p,_⟩ := Spot.Ordered.single_board
  refine ⟨quick,r,g,k,c,v,fun w n => ⟨ten p b n,fun d => ?_⟩⟩
  have t := (ten p b n d).dropped
  exact ⟨t.obstruction,⟨splitCycle ℤ t⟩⟩

theorem source_bill (c : ∀ x, Positive.compiled x (C x))
    (s : PNP.Weaving.Supply) (x : W) (f : W → W) :
    let u := BarrierRoundTrip.LapPrice.joint s (ledger f x)
    let q := precision x
    u.precise q ∧ u.first.price q+q*weight f x (C x)=fullPrice x ∧
    u.second.price q=q*weight f x (C x) ∧ u.charge q=fullPrice x ∧
    ∀ v : Joint s (Shores.span x), v.precise q → u.charge q≤v.charge q := by
  obtain ⟨p,h,_,_,m⟩ := Positive.Lap.source_settlement s f x
  have r := bills (c x) f
  exact ⟨p,r.2.2.2.1,r.2.1,h,m⟩

theorem under (c : ∀ x, Positive.compiled x (C x))
    (b : ∀ x, Built x (G x)) (e : P=NP) :
    easy C fullGate 0 ∧
    ∃ (s : PNP.Weaving.Supply) (f : W → W), RunsOn (fun _ => True) f ∧
      ∀ x, let u := BarrierRoundTrip.LapPrice.joint s (ledger f x)
           let q := precision x
           let L := slots fullGate x (C x) true false
           let R := returnMap x (C x)
           u.precise q ∧ u.first.price q=fullPrice x ∧ u.second.price q=0 ∧
           u.charge q=fullPrice x ∧ beta L=beta R+1 ∧
           (∃! a, blocked L R a) := by
  obtain ⟨s,f,h,k⟩ := Positive.Lap.under_equality e
  refine ⟨enough c _ e le_rfl,s,f,h,fun x => ?_⟩
  have v := valuation (D:=fullGate) (c x) (b x) (all_sound _ _)
  have p := all c b (D:=fullGate) (fun _ => all_sound _ _) (FPPred.const (true=true))
  exact ⟨(k x).1,(k x).2.1,(k x).2.2.1,(k x).2.2.2,v.1,p.2.1 _⟩

end
end KnotRoundTrip.Next.SlotSpace
