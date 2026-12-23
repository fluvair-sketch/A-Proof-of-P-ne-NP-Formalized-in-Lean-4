import ThirdSignal

/-! Classify the five smallest positive address enlargements.
For 1 through 4 one binary probe separates two specific rows.
At 5 all binary tables in the inventory agree on every pair. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip FixedTests SecondExchange
open Weave.OddCube (Corner origin add)
open PNP.TriangleSimulation Cone VerifierLift.Binary
open scoped Classical
noncomputable section

def testCorner (h : ℕ) : Corner :=
  if h=1 then (false,false,true) else (false,true,false)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem loud {h : ℕ} (lo : 0<h) (hi : h≤4) : measure h (testCorner h)=1 := by
  rcases (show h=1 ∨ h=2 ∨ h=3 ∨ h=4 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem silent_five (c : Corner) : measure 5 c=0 := by
  rcases c with ⟨b,d,r⟩
  cases b <;> cases d <;> cases r <;> decide +kernel

def channel (z : Fin 5) : Bit := if z=1 then 1 else 0

theorem excluded (f : CNF) {h : ℕ} (lo : 0<h) (hi : h≤4)
    (a : Bits) (l : a.length=2+4*h) :
    ¬Together 2 (Static.base (word f h)) (Static.main a) := by
  intro g
  let i := e (testCorner h)
  let j := e origin
  have t : shiftRow i j=testCorner h := by
    simp only [i,j,shiftRow,Equiv.symm_apply_apply]
    exact (by decide : ∀ c : Corner, add c origin=c) _
  have eq : signature 2 (pair (front f h) (PrefixView.rest a i))=
      signature 2 (pair (front f h) (PrefixView.rest a j)) := g i j
  have p := PrefixView.parity (d:=1) (by decide) (by decide) eq channel
  change val (radius 1 (full f h a i)) (rowLine f h a i channel)=
    val (radius 1 (full f h a j)) (rowLine f h a j channel) at p
  have ls : h≤5 := by omega
  rw [radius,radius,radius_wire f ls l i,radius_wire f ls l j,pow_one] at p
  have q := first_clock f ls l i j channel
  rw [difference,val,affine,←val,←val,p,double,t,loud lo hi] at q
  exact (by decide : (0:Bit)≠(channel 0+channel 1)*1) q

theorem sound5 (f : CNF) (a : Bits) (l : a.length=22)
    (i j : Circuit.I) (s : Fin 5 → Bit) {d : ℕ} (lo : 0<d) (hi : d≤2) :
    val (radius d (full f 5 a i)) (rowLine f 5 a i s)=
      val (radius d (full f 5 a j)) (rowLine f 5 a j s) := by
  have c : a.length=2+4*5 := l
  rw [radius,radius,radius_wire f le_rfl c i,radius_wire f le_rfl c j]
  have q : val ((H f+56*5)^d) (difference f 5 a i j s)=0 := by
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · rw [pow_one,first_clock f le_rfl c i j s,silent_five,mul_zero]
    · exact second_clock f le_rfl c i j s
  rw [difference,val,affine,←val,←val] at q
  exact (by decide : ∀ x y : Bit, x+y=0 → x=y) _ _ q

theorem geometry_rows (f : CNF) (a : Bits) (l : a.length=22) :
    Together 2 (Static.base (word f 5)) (Static.main a) := by
  intro i j
  change (inventory 2).map (fun c => c.answer (full f 5 a i)) =
    (inventory 2).map (fun c => c.answer (full f 5 a j))
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ mem
  obtain ⟨⟨lo,hi⟩,u,v⟩ := mem_inventory.mp mem
  change 0<d at lo
  change d≤2 at hi
  change 0<m at u
  change m≤2 at v
  rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
  · exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
  · have span (z : LivePairs.Query) : (raw z).length+2≤radius d (raw z) := by
      simpa only [radius,pow_one] using Nat.pow_le_pow_right (show 0<(raw z).length+2 by omega) lo
    apply congrArg Fin.val
    exact VerifierLift.Binary.common (span (front f 5,PrefixView.rest a i))
      (span (front f 5,PrefixView.rest a j)) (PrefixView.first_eq _ _ _) t
      (sound5 f a l i j t.seed lo hi)

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.excluded
#print axioms Elevator.Third.Wide.geometry_rows
