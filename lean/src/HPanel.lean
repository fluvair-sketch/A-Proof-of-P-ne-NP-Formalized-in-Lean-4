import HiddenPhase
import RingBridge

/-! At phase m all old positions can be revisited. A request chooses
one lane of EACH new rail level and one physical return identification
on the growing ring (both endpoints). All four ring seeds are exposed.
The selection is made before viewing this phase's new boundary. -/
namespace KnotRoundTrip.Next.Switch
open DoubleRail OpenRail RingPlay
open scoped Classical
noncomputable section

structure Request where
  evenLane : Bool
  oddLane : Bool
  closure : Bool

abbrev Schedule := ℕ → Request
def onLevel (v : Request) (i : ℕ) := if i%2=0 then v.evenLane else v.oddLane
def route (u : Schedule) : Route := fun i => !onLevel (u (i/2)) i
def mask (u : Schedule) : Mask := fun j => (u (j-1)).closure

def seeRail (c : Request) (m : ℕ) : Vertex → Prop
  | .base _ => True
  | .level i a => i<2*m+2 ∧ (2*m ≤ i → a=onLevel c i)

def seeRing (c : Request) (m : ℕ) (v : Site) :=
  inside (m+1) v.1 ∧ (v.1=(↑(m+1:ℕ):ℤ) → v.2=c.closure) ∧
    (v.1= -(↑(m+1:ℕ):ℤ) → (!v.2)=c.closure)

theorem rail (u : Schedule) {m n : ℕ} (le : m≤n) (b : Bool) (v : Vertex)
    (ok : seeRail (u m) m v) :
    DoubleRail.read (half (route u) n b) v = DoubleRail.read (ray (route u)) v := by
  have bound : 2*n+1≤reach n b := by unfold reach;split <;> omega
  cases v with
  | base c => exact read_base _ (by omega) _
  | level i a =>
    by_cases old : i+1 < reach n b
    · exact Counterplay.early _ _ _ _ old
    apply Counterplay.off
    obtain ⟨hi,r⟩ := ok
    rw [route,show i/2=m by omega,r (by omega)]
    cases onLevel (u m) i <;> decide

theorem ring (u : Schedule) {m n : ℕ} (le : m≤n) (b : Bool) (s : Seed) (v : Site)
    (ok : seeRing (u m) m v) :
    logLine (mask u) s (n+1) b v.1 v.2=star (mask u) s v.1 v.2 := by
  have l := ok.1.1
  have h := ok.1.2
  apply line _ _ (Nat.succ_pos _) _ _ _ ⟨by omega,by omega⟩
  · intro e
    have eq : n=m := by omega
    subst n;right;exact ok.2.1 e
  intro e
  have eq : n=m := by omega
  subst n;right;exact ok.2.2 e

/-- This very pair of rail solutions can be separated immediately by
checking both current lanes at either of the two new levels. -/
theorem both_rail (u : Schedule) (n i : ℕ) (l : 2*n ≤ i) (r : i<2*n+2) :
    ∃ a, DoubleRail.read (half (route u) n false) (.level i a) ≠
         DoubleRail.read (half (route u) n true) (.level i a) := by
  let a := route u i
  refine ⟨a,?_⟩
  intro e
  have p : okAt (half (route u) n false) (.level i a) ↔
      okAt (half (route u) n true) (.level i a) := by unfold okAt;rw [e]
  have h := not_congr p
  rw [half,half,fault,fault] at h
  simp only [reach,Bool.false_eq_true,ite_false,ite_true,a,and_true] at h
  omega

/-- The complementary physical identification is the unique such
return edge. The two endpoint copies of the chosen one are visible. -/
theorem both_ring (u : Schedule) (s : Seed) (n : ℕ) (a : Bool) :
    wire (mask u) s (n+1) false (↑(n+1:ℕ):ℤ) a =
    wire (mask u) s (n+1) true (↑(n+1:ℕ):ℤ) a ↔ a=(u n).closure :=
  one_difference _ _ _ (Nat.succ_pos _) _

theorem two_slots (u : Schedule) (s : Seed) (b : Bool) {m n : ℕ} (le : m≤n) :
    let j : ℤ := ↑(m+1:ℕ)
    let a := (u m).closure
    wire (mask u) s (n+1) b j a = OpenRail.edge (mask u) s j a ∧
    wire (mask u) s (n+1) b (-j-1) (!a) = OpenRail.edge (mask u) s j a :=
  ReturnChoice.preserves_pair _ _ _ (Nat.succ_pos m) (Nat.succ_le_succ le)

end
end KnotRoundTrip.Next.Switch
