import LapPartition
import VLSharpReplay

/-!
The original precision predicate only sees the two sums of error matrices.
For every prescribed pair of histories all feasible ordered charges are
identical, even simultaneously as functions of q. All the billed pieces
(including their individual rectangular factors) are left untouched.
-/
namespace VerifierLift.Retarget
noncomputable section
open PNP Replay BarrierRoundTrip ArithmeticTransfer
variable {E n q : ℕ}

/-- Put the signed displacement in the G slot of each bill. No assumption
that these two arbitrary G slots are separately divisible is made. -/
def shift {A : Square E} (b : Bill (E:=E) A) (B : Square E) : Bill (E:=E) B where
  count := b.count
  parts := b.parts
  G := b.G + (B - A)
  L := b.L
  identity := by
    have e := b.identity
    calc
      B = A + (B-A) := by abel
      _ = _ := by nth_rw 1 [e]; abel

def move (u : Book E) (r : Run E) : Book E where
  run := r
  first := shift u.first _
  second := shift u.second _

theorem invariants (u : Book E) (r : Run E) :
    (move u r).run = r ∧
    (move u r).first.G + (move u r).second.G = u.first.G + u.second.G ∧
    (move u r).first.L = u.first.L ∧ (move u r).second.L = u.second.L ∧
    (move u r).first.price = u.first.price ∧ (move u r).second.price = u.second.price := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl⟩
  change u.first.G + ((r.Z-r.Zhat) - (u.run.Z-u.run.Zhat)) +
    (u.second.G + ((r.Zhat-r.F) - (u.run.Zhat-u.run.F))) = _
  unfold Run.Z Run.F
  abel

theorem precise (u : Book E) (r : Run E) (q : ℕ) :
    Accurate (move u r) q ↔ Accurate u q := by
  unfold Accurate
  rw [(invariants u r).2.1]
  rfl

/-- This uses arbitrary legal supplies as well as arbitrary runs. -/
def replace {s : Weaving.Supply} (u : Joint s n) (t : Weaving.Supply)
    (r : Run (3*n)) : Joint t n := LapPrice.joint t (move u.toBook r)

theorem replace_spec {s : Weaving.Supply} (u : Joint s n) (t : Weaving.Supply)
    (r : Run (3*n)) :
    (replace u t r).run = r ∧
    (replace u t r).first.price = u.first.price ∧
    (replace u t r).second.price = u.second.price ∧
    ∀ q, (replace u t r).precise q ↔ u.precise q :=
  ⟨rfl,rfl,rfl,precise u.toBook r⟩

def Feasible (s : Weaving.Supply) (r : Run (3*n)) (q a b : ℕ) :=
  ∃ u : Joint s n, u.run = r ∧ u.precise q ∧ u.first.price q=a ∧ u.second.price q=b

theorem all_pairs (s t : Weaving.Supply) (r v : Run (3*n)) (q a b : ℕ) :
    Feasible s r q a b ↔ Feasible t v q a b := by
  constructor
  · rintro ⟨u,_,ok,l,h⟩
    obtain ⟨hr,hl,hh,hp⟩ := replace_spec u t v
    exact ⟨replace u t v,hr,(hp q).mpr ok,(congrFun hl q).trans l,(congrFun hh q).trans h⟩
  · rintro ⟨u,_,ok,l,h⟩
    obtain ⟨hr,hl,hh,hp⟩ := replace_spec u s r
    exact ⟨replace u s r,hr,(hp q).mpr ok,(congrFun hl q).trans l,(congrFun hh q).trans h⟩

/-- Prescribe both histories and the exact dimension split independently,
using actual factors from the original partition book. -/
theorem split (r : Run E) {k : ℕ} (le : k ≤ 2^E) :
    ∃ u : Book E, u.run=r ∧ u.first.G+u.second.G=0 ∧ u.first.L=0 ∧ u.second.L=0 ∧
    ∀ q, Accurate u q ∧ u.first.price q=q*(2^E-k) ∧ u.second.price q=q*k ∧
      u.total q=q*2^E ∧ (E+1 ≤ q → ∀ v : Book E, Accurate v q → u.total q ≤ v.total q) := by
  have bound : k ≤ (Finset.univ : Finset (Slot E)).card := by simpa [Slot] using le
  obtain ⟨A,_,sz⟩ := Finset.exists_subset_card_eq bound
  let p := LapPrice.partitionBook A
  refine ⟨move p r,rfl,?_,rfl,rfl,fun q => ?_⟩
  · rw [(invariants p r).2.1]
    exact add_zero (0 : Square E)
  have ok : Accurate (move p r) q := (precise p r q).mpr (LapPrice.partition_ok A q)
  have eq := LapPrice.bills A q
  rw [sz] at eq
  refine ⟨ok,eq.1,eq.2.1,eq.2.2,fun hq v good => ?_⟩
  exact eq.2.2.trans_le (Window.total v hq good)

theorem on_source (s : Weaving.Supply) (r : Run (3*n)) {k : ℕ} (le : k ≤ 2^(3*n)) :
    ∃ u : Joint s n, u.run=r ∧ u.first.G+u.second.G=0 ∧ u.first.L=0 ∧ u.second.L=0 ∧
    ∀ q, u.precise q ∧ u.first.price q=q*(2^(3*n)-k) ∧ u.second.price q=q*k ∧
      u.charge q=q*2^(3*n) ∧
      (3*n+1 ≤ q → ∀ v : Joint s n, v.precise q → u.charge q ≤ v.charge q) := by
  obtain ⟨u,h,g,l,m,c⟩ := split r le
  refine ⟨LapPrice.joint s u,h,g,l,m,fun q => ?_⟩
  obtain ⟨ok,a,b,d,best⟩ := c q
  exact ⟨ok,a,b,d,fun hq v good => best hq v.toBook good⟩

end
end VerifierLift.Retarget
