import SpotAddress

/-! Compare the actual two-leg arithmetic ledger. The original cost
probe is not the maximum. Both numerical bills agree, even when one
fiber is disconnected and its counterpart is path connected. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Positive.Lap
open Thread (candidate)
open Shores (span side payload)
open scoped Classical
noncomputable section

theorem at_probe (x a : W) : Positive.witness x (probe x) a ↔
    a.length=span x ∧ side a=true ∧ ThreeSAT.Witness x (payload a) := by
  constructor
  · rintro ⟨_,⟨h,e|w⟩,le⟩
    · rw [e] at le;exact (not_lt_of_ge le (Positive.Lap.above x)).elim
    exact ⟨h,w⟩
  rintro ⟨h,u,v⟩
  exact ⟨Positive.Lap.width x,⟨h,.inr ⟨u,v⟩⟩,
    (Thread.preferred (show side (probe x)=false from rfl) u
      (by rw [Positive.Lap.width,span];omega)).le⟩

theorem probe_change (s : Bool) (z a : W) :
    Positive.witness (text z) (probe (text z)) (permute s a) ↔
      Positive.witness (emit s z) (probe (emit s z)) a := by
  rw [at_probe,at_probe,positive_address]

theorem profile {f g : W → W} {s : Bool} {z : W}
    (answer : emit s z∈Positive.Lap.solved f ↔ text z∈Positive.Lap.solved g) :
    (losses f (emit s z)).card=(losses g (text z)).card := by
  have m (a : W) : a∈losses f (emit s z) ↔ permute s a∈losses g (text z) := by
    rw [in_losses,in_losses,miss,miss,probe_change,answer]
  have v : Function.Involutive (permute s) := fun a => (properties s a).2.2.2
  refine Finset.card_bij (fun a _ => permute s a) (fun a t => (m a).mp t)
    (fun _ _ _ _ h => v.injective h) ?_
  intro a h
  exact ⟨_,(m _).mpr (by rw [v a];exact h),v a⟩

def charges (f : W → W) (x : W) :=
  ((ledger f x).first.price (precision x),(ledger f x).second.price (precision x))

theorem same_bills {f g : W → W} {s : Bool} {z : W}
    (answer : emit s z∈Positive.Lap.solved f ↔ text z∈Positive.Lap.solved g) :
    charges f (emit s z)=charges g (text z) ∧
    (ledger f (emit s z)).total (precision (emit s z)) =
      (ledger g (text z)).total (precision (text z)) := by
  obtain ⟨_,_,_,a,b,c,_⟩ := settle f (emit s z)
  obtain ⟨_,_,_,d,e,h,_⟩ := settle g (text z)
  rw [charges,charges,a,b,c,d,e,h,profile answer]
  simp only [fullPrice,precision,aligned s z,and_self]

theorem matched (s : Bool) (z : W) :
    charges Positive.self (emit s z)=charges Positive.self (text z) := by
  have never (x : W) : x∉Positive.Lap.solved Positive.self := mt (Positive.self_test _ _).mp (outside x)
  exact (same_bills (iff_of_false (never _) (never _))).1

theorem total (f : W → W) (s : Bool) (z : W) :
    (ledger f (emit s z)).total (precision (emit s z)) =
      (ledger f (text z)).total (precision (text z)) := by
  rw [(settle _ _).2.2.2.2.2.1,(settle _ (text z)).2.2.2.2.2.1]
  simp only [fullPrice,precision,aligned s z]

theorem perfect {f : W → W} (q : RunsOn (fun _ => True) f) (s : Bool) (z : W) :
    charges f (emit s z)=charges f (text z) ∧
    (ledger f (emit s z)).second.price (precision (emit s z))=0 := by
  have e (x : W) : x∈Positive.Lap.solved f ↔ x∈ThreeSAT.language := by
    refine ⟨fun h => (probe_yes _).mp ((Positive.projection _ _).mp ⟨_,h⟩),?_⟩
    exact fun h => (q.2.1.2 x True.intro _ ((probe_yes _).mpr h)).1
  have t : emit s z∈Positive.Lap.solved f ↔ text z∈Positive.Lap.solved f := by rw [e,e,answer,decision]
  refine ⟨(same_bills t).1,?_⟩
  have no : emit s z∉missed f := by
    intro h
    obtain ⟨p,v⟩ := (missed_iff _ _).mp h
    exact v ((e _).mpr p)
  have low := not_lt.mp (mt (strict_on_first f (emit s z)).mp no)
  have v := (settle f (emit s z)).2.2.2.2.2.1
  rw [PNP.Replay.Book.total] at v;omega

end
end KnotRoundTrip.Next.Spot
