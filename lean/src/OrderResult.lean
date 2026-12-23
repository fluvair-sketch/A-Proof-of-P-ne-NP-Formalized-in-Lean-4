import OrderCounts

/-! End-to-end comparison with ten genuinely different assignments,
on an injectively indexed unbounded family. Both variants use exactly
the same central output at every address, even at the maximum. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (Public Built best)
open Positive.Lap (RunsOn fullPrice)
open Chambers.Geo (Space cube)
open Shores (payload span)
open JointLink (x0 y0)
open scoped Classical
noncomputable section

theorem zero_projection {w : W} {i : ℕ} (h : i<w.length+2) :
    let z := Free.board w
    project z (Assignment.get (sample z i))=Chambers.zero := by
  let z := Free.board w
  have l : (sample z i).length≤cut z := by
    cases i with
    | zero => exact spacer z
    | succ i =>
      rw [sample,length_single]
      exact (used (w:=w) (i:=i) (by omega)).2.1
  have e : TapeCuts.skip (cut z) (Assignment.get (sample z i))=Chambers.zero := by
    funext j;exact Assignment.get_of_length_le (l.trans (Nat.le_add_left _ _))
  change project z _=_
  rw [project,e]
  funext i;simp [Chambers.trim,Chambers.zero]

def bad (z : W) (p : Space) := p∈cube (Elevator.Middle.expand z) ∧
  ¬IsConnected (after false z p)
theorem classify (z : W) (p : Space) : bad z p ↔ p=0 ∧ on z := by
  refine ⟨fun t => (classification t.1).1.mp t.2,?_⟩
  rintro ⟨rfl,h⟩
  have v : (0:Space)∈cube (Elevator.Middle.expand z) :=
    bottom ▸ Chambers.Geo.include_vertex h.2
  exact ⟨v,(classification v).1.mpr ⟨rfl,h⟩⟩

structure Data (g c : W → W) (z : W) (d : Bool) : Prop where
  maximum : best (code d z) (name z 0)
  twenty : Reverse.Counts (atZ 9 z) (code d z) (c (code d z)) 19
  slots : ∀ i j, Reverse.slots (atZ 9 z) (code d z) (c (code d z)) i j=expected 9 z i j
  one : ∀ a, Reverse.missing (atZ 9 z) (code d z) a ↔ a=name z 0
  reliable : Plain.sound (code d z) (g (code d z)) (gate 9 z)
  nineteen : Plain.price (code d z) (g (code d z)) (gate 9 z)=19
  minimum : Plain.price (code d z) (g (code d z)) (gate 0 z)=1
  route : ∀ j, Reverse.backward x0 (JointLink.Artin.lock x0 y0 j)
    (atZ 9 z) (code d z)≠1
  unlinked : ∀ (G : Type) [Group G] (X F : G), Reverse.backward X F (atZ 0 z) (code d z)=1
  tested : ∀ i<10, ThreeSAT.Witness (code d z) (sample z i) ∧
    project z (Assignment.get (sample z i))=Chambers.zero ∧
    ¬∃ v,k15 (sample z i) v
  all_queries : ∀ a, center crown (pair z a)=reply crown (pair (code d z) a) ∧
    ((center crown (pair z a)=[]) ↔ ¬Positive.yes (code d z) a) ∧
    (Positive.yes (code d z) a → Positive.exhaustive (code d z) a (center crown (pair z a)))
  clock : observedAt (reply crown) (code d z) (name z 0)
  bills : charges (reply crown) (code d z)=(fullPrice (code false z),0)

variable {g c : W → W} {w : W}
theorem certify (b : ∀ x, Built x (g x)) (p : ∀ x, Positive.compiled x (c x))
    (l : 8≤w.length) (d : Bool) : Data g c (Free.board w) d := by
  let z := Free.board w
  let x := code d z
  have i : family x := ⟨w,d,rfl⟩
  obtain ⟨h,t,u,r⟩ := counts b p (w:=w) (n:=9) (by omega) d
  have m : Plain.price x (g x) (gate 0 z)=1 := (counts b p (w:=w) (n:=0) (by omega) d).1
  have a : Plain.sound x (g x) (atZ 9 z x) := safe b 9 w d
  have y : Plain.sound x (g x) (atZ 0 z x) := safe b 0 w d
  refine ⟨top w d,t,u,r,a,h,m,?_,(LiftAnswers.charge (b x) y m).2.2.2.2.2,
    ?_,fun v => ⟨coincide (Free.yes w) (fun j => valid_both j w) v d,
      correct w d v⟩,report control i (top w d),?_⟩
  · intro j
    have ex := Reverse.totals (p x) (b x) a
    have last : Plain.price x (g x) (Reverse.norm (atZ 9 z) x)=19 := ex.2.1.symm.trans t.right
    exact (Reverse.detect (b x) a j).1.mpr ((Reverse.amounts (b x) a).2.2.1.mp (by omega))
  · intro j m
    have le : j<w.length+2 := by omega
    exact ⟨is_witness d le,zero_projection le,by rw [copy_ok,high_all];decide⟩
  rw [(paid control i).1]
  simp only [x,z,fullPrice,Positive.Lap.precision,span,len]

theorem single_board :
    Public (gate 0) ∧ Public (gate 9) ∧ RunsOn family (reply crown) ∧ center crown∈FP ∧
    ∃ g∈FP, ∃ c∈FP, (∀ x, Built x (g x)) ∧ (∀ x, Positive.compiled x (c x)) ∧
    ∀ w : W, 8≤w.length →
      let z := Free.board w
      (∀ d, Data g c z d) ∧
      (∀ i<10, ∀ j<10, i≠j → ∃ k, (∀ d, occurs (print d z) k) ∧
        Assignment.get (sample z i) k≠Assignment.get (sample z j) k) ∧
      (∀ a, Positive.yes (code false z) a ↔ Positive.yes (code true z) a) ∧
      (∃! y, bad z y) ∧
      (∀ y∈cube (Elevator.Middle.expand z), IsPathConnected (after true z y)) := by
  obtain ⟨g,h,b⟩ := Thread.build
  obtain ⟨c,v,p⟩ := Positive.build
  refine ⟨public_gate _,public_gate _,control,(fp crown_fp).2,g,h,c,v,b,p,?_⟩
  intro w t
  let z := Free.board w
  exact ⟨certify b p t,fun i l j r n => actual (w:=w) (i:=i) (j:=j) (by omega) (by omega) n,
    all_inputs (Free.yes w),⟨0,(classify _ _).mpr ⟨rfl,Free.yes w⟩,
      fun _ y => ((classify _ _).mp y).1⟩,fun _ q => (classification q).2⟩

end
end KnotRoundTrip.Next.Spot.Ordered
