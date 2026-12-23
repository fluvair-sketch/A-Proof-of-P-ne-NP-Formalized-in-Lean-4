import TicketSplits

/-! Exact count of addresses for the original full gate.
Only one chargeable coordinate per address, with multiplicities
computed from the total decoder and not from auxiliary CNF solutions. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

def witnesses (x : W) := keySet (x.length+1) (ThreeSAT.Witness x)
def fixed (x : W) (n : ℕ) := (Expo.widthSet n).filter (ThreeSAT.Witness x)
def count (x : W) (n : ℕ) := (fixed x n).card
def rank (x : W) := (losses Positive.self x).card
def weight (N m : ℕ) := 4^(N-m+1)

theorem inside : v∈witnesses x ↔ ThreeSAT.Witness x v :=
  mem_keySet.trans ⟨And.right,fun p => ⟨ThreeSAT.witness_length_le _ _ p,p⟩⟩

theorem at_width {n : ℕ} : v∈fixed x n ↔ v.length=n ∧ ThreeSAT.Witness x v := by
  rw [fixed,mem_filter,Expo.mem]

theorem group (p : ThreeSAT.Witness x v) :
    ((losses Positive.self x).filter (fun a => payload a=v))=(copies x v).image (showAt v) := by
  ext a
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨q,rfl⟩
    exact split q
  rintro ⟨r,t,rfl⟩
  exact ⟨ready _ p _ t,decode _ _⟩

theorem multiplicity (p : ThreeSAT.Witness x v) :
    ((losses Positive.self x).filter (fun a => payload a=v)).card=weight (x.length+1) v.length := by
  rw [group p,card_image_of_injective _ (unique _),copies,card_product,card_univ,
    Fintype.card_bool,Expo.size,(budget p).2,weight,show 4=(2:ℕ)^2 by rfl,←pow_mul,
    show 2*(x.length+1-v.length+1)=2*(x.length+1-v.length)+1+1 by omega,pow_succ]
  exact Nat.mul_comm _ _

theorem volume (x : W) :
    rank x=∑ v∈witnesses x, weight (x.length+1) v.length := by
  have g : (↑(losses Positive.self x) : Set W).MapsTo payload (↑(witnesses x)) :=
    fun a p => inside.mpr ((positive _ _).mp p).2.2
  rw [rank,card_eq_sum_card_fiberwise g]
  exact sum_congr rfl (fun v e => multiplicity (inside.mp e))

theorem series (x : W) :
    rank x=∑ m∈range (x.length+2), count x m*weight (x.length+1) m := by
  have u : (↑(witnesses x) : Set W).MapsTo List.length (↑(range (x.length+2))) :=
    fun v p => mem_range.mpr (Nat.lt_succ_of_le (ThreeSAT.witness_length_le _ _ (inside.mp p)))
  rw [volume,← sum_fiberwise_of_maps_to u]
  apply sum_congr rfl
  intro i _
  have m : ((witnesses x).filter (fun v => v.length=i))=fixed x i := by
    ext v;rw [mem_filter,inside,at_width,and_comm]
  rw [m]
  calc
    _ = ∑ _v∈fixed x i, weight (x.length+1) i := by
      apply sum_congr rfl
      intro v h;rw [(at_width.mp h).1]
    _ = _ := by rw [sum_const,smul_eq_mul];rfl

theorem exact (c : Positive.compiled x y) :
    SlotSpace.beta (SlotSpace.returnMap x y)=rank x := by
  have h : x∉solved Positive.self := mt (Positive.self_test _ _).mp (Positive.Lap.outside _)
  rw [rank,(SlotSpace.mass c _).1,SlotSpace.weight,ite_eq_right h]

theorem full (p : ThreeSAT.Witness x v) : 4^(x.length+1-v.length+1)≤rank x := by
  rw [volume]
  exact single_le_sum (f:=fun (a : W) => weight (x.length+1) a.length)
    (fun _ _ => Nat.zero_le _) (inside.mpr p)

theorem divisible (x : W) : 4∣rank x := by
  rw [volume]
  exact Finset.dvd_sum fun v _ => by rw [weight,pow_succ];exact dvd_mul_left _ _

theorem nonzero (x : W) : 0<rank x ↔ x∈SAT3 :=
  by rw [rank,Positive.Lap.has_loss,Positive.Lap.copy_example]

theorem sharp (x : W) : 4≤rank x ↔ x∈SAT3 := by
  rw [←nonzero]
  exact ⟨fun h => by omega,fun h => Nat.le_of_dvd h (divisible _)⟩

end
end KnotRoundTrip.Next.Tickets
