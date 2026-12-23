import PublicParity
import HistoryNormalize

/-! Every physical cell of a positive public word is compulsory
in the total language, even where changing valid data would not
change the decision. This control separates syntax from semantics. -/
namespace Elevator.PublicParity
open Complexity KnotRoundTrip.Next PNP.ClockBridge
open scoped Classical
noncomputable section
variable {n t : ℕ} {M : TM n} {x : Bits}

def read (M : TM n) (x : Bits) (i j : ℕ) :=
  ∃ c, M.reachesIn j (M.initCfg x) c ∧ c.input.head=i+1

def firstRead (M : TM n) (x : Bits) (i j : ℕ) :=
  read M x i j ∧ ∀ l<j, ¬read M x i l

theorem all (ok : History.Correct M Circuit.closed) (yes : x∈Circuit.closed)
    (stop : Horizontal.stopped M x t) (i : ℕ) (inside : i<x.length) :
    ∃! j, j<t ∧ firstRead M x i j := by
  obtain ⟨y,len,no,whereAt⟩ := rival yes i inside
  obtain ⟨T,run⟩ := History.clock ok
  let s := T x.length
  let P := Multiple.single M s
  have dec := TM.decidesInTimeSpace_of_decidesInTime run
  obtain ⟨q,t0,_,r,z,acc,_⟩ := run x
  obtain ⟨w,r',z'⟩ := stop
  have eq : t=t0 := Horizontal.unique_time r' r z' z
  have right : Information.correctAt P Circuit.closed x t := by
    rw [Information.correctAt,eq,decide_eq_false (not_not.mpr yes)]
    exact (Multiple.simulation (dec.1 x) r z).trans (by simp [acc yes])
  have ex : ∀ _a : Unit, ∃ j, Information.correctAt P Circuit.closed y j := by
    intro _
    obtain ⟨j,_,p⟩ := Multiple.local_step dec x.length y len
    exact ⟨j,p⟩
  have different : Information.conflicts Circuit.closed x (fun _ : Unit => y) :=
    fun _ => iff_of_true yes no
  obtain ⟨j,⟨lt,_,seen⟩,_⟩ := Information.must different right ex ()
  have here : read M x i j := by
    obtain ⟨d,g⟩ := History.earlier_cfg r' lt.le
    have pos : Information.reads P x j=(d.input.head:ℤ) :=
      (Multiple.aligned (dec.1 x) .refl (Multiple.initial M s x) g).pos
    exact ⟨d,g,Int.ofNat.inj (pos.symm.trans ((whereAt _).mp seen))⟩
  have reach : ∃ l, read M x i l := ⟨j,here⟩
  have before : Nat.find reach<t := lt_of_le_of_lt (Nat.find_min' reach here) lt
  exact ⟨Nat.find reach,⟨before,Nat.find_spec reach,fun _ a => Nat.find_min reach a⟩,
    fun l a => le_antisymm (le_of_not_gt (fun q => a.2.2 _ q (Nat.find_spec reach)))
      (Nat.find_min' reach a.2.1)⟩

theorem scan (ok : History.Correct M Circuit.closed) (yes : x∈Circuit.closed)
    (stop : Horizontal.stopped M x t) : x.length≤t := by
  choose j h using fun i : Fin x.length => (all ok yes stop i.val i.isLt).exists
  let assignment := fun i => (⟨j i,(h i).1⟩ : Fin t)
  have inj : Function.Injective assignment := by
    intro a b e
    have time : j a=j b := congrArg Fin.val e
    obtain ⟨p,g,v⟩ := (h a).2.1
    obtain ⟨q,f,w⟩ := (h b).2.1
    rw [time] at g
    rw [History.unique_cfg g f] at v
    exact Fin.ext (Nat.succ.inj (v.symm.trans w))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end
end Elevator.PublicParity
#print axioms Elevator.PublicParity.all
#print axioms Elevator.PublicParity.scan
