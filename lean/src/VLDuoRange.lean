import VLDuoOptimum

/-!
One literal swap. Vary only two public input coordinates and reach
every charge between 64q and 65q-1 inclusive. The table and both
histories remain fixed. In particular (1,5) exposes one unit.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open PNP Replay
open Signal (I delta)
variable {q t c h : ℕ} {r : Run 6}

def tune (h : ℕ) := 3*2^h-2

theorem calibration (hq : 7≤q) (lt : h<q) :
    depth q (tune h) (tune h)=h := by
  have big : 0<(2:ℕ)^h := by positivity
  have eq : tune h+2=2^h*3 := by unfold tune;omega
  refine value (Or.inl ⟨3,⟨1,rfl⟩,eq⟩) (Dvd.intro 3 eq.symm) ?_
  intro j p bad
  have div : 2^(q-j)∣tune h := by
    have u : 2^q=2^j*2^(q-j) := by
      rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [u,mul_dvd_mul_iff_left (by positivity : (2:ℕ)^j≠0)] at bad
    exact bad
  by_cases a : h=1
  · have lower : 8∣tune h := (pow_dvd_pow 2 (show 3≤q-j by omega)).trans div
    rw [a,show tune 1=4 from rfl] at lower
    omega
  · have x : 4∣tune h := (pow_dvd_pow 2 (show 2≤q-j by omega)).trans div
    have y : 4∣2^h := pow_dvd_pow 2 (show 2≤h by omega)
    omega

theorem range (eq : DefectBill.change r=delta 1) (hq : 7≤q) (lt : h<q)
    (literal : Bool) :
    IsLeast (costs false literal q (point (tune h)) r) (q*64+h) ∧
    IsLeast (costs true literal q (point (tune h)) r) (q*64+min q (2*h)) := by
  have a := exact_price eq hq (tune h) false literal
  have b := exact_price eq hq (tune h) true literal
  simp only [price,one_mul,calibration hq lt,Bool.false_eq_true,ite_false,ite_true] at a b
  exact ⟨a,b⟩

theorem at_five (q c : ℕ) : depth q 4 (c*4)=if 2^q∣c*4 then 0 else 1 := by
  by_cases h : 2^q∣c*4
  · rw [ite_eq_left h]
    exact value (Or.inr (by simpa using h)) (one_dvd _) (by intro;omega)
  · rw [ite_eq_right h]
    refine value (Or.inl ⟨3,⟨1,rfl⟩,by decide⟩) (by decide) ?_
    intro i lt
    rwa [show i=0 by omega,pow_zero,one_mul]

theorem pair (eq : DefectBill.change r=delta c) (hq : 7≤q) (noWrap : 4*c<2^q)
    (literal : Bool) :
    IsLeast (costs false literal q (point 4) r) (q*64+if c=0 then 0 else 1) ∧
    IsLeast (costs true literal q (point 4) r) (q*64+if c=0 then 0 else 2) := by
  have e : 2^q∣c*4 ↔ c=0 := by
    rw [Nat.mul_comm c 4]
    constructor
    · intro y
      by_contra n
      exact not_lt_of_ge (Nat.le_of_dvd (by omega) y) noWrap
    · intro n;rw [n,mul_zero];exact dvd_zero _
  have x := exact_price eq hq 4 false literal
  have y := exact_price eq hq 4 true literal
  by_cases z : c=0
  · simp only [price,at_five,ite_eq_left (e.mpr z),Bool.false_eq_true,ite_false,
      ite_true,mul_zero,Nat.min_zero] at x y
    rw [ite_eq_left z,ite_eq_left z];exact ⟨x,y⟩
  · simp only [price,at_five,ite_eq_right (mt e.mp z),Bool.false_eq_true,ite_false,
      ite_true,mul_one,min_eq_right (by omega : 2≤q)] at x y
    rw [ite_eq_right z,ite_eq_right z];exact ⟨x,y⟩

theorem all_24 (eq : DefectBill.change r=delta 1) :
    (∀ h<24, IsLeast (costs false true 24 (point (tune h)) r) (1536+h)) ∧
    IsLeast (costs false true 24 (point 4) r) 1537 ∧
    IsLeast (costs false true 24 (point 2) r) 1538 := by
  have e : depth 24 2 (1*2)=2 := by
    apply value (Or.inl ⟨1,⟨0,rfl⟩,by decide⟩) (by decide)
    intro j a
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide
  have c := exact_price eq (by decide : 7≤24) 2 false true
  rw [price,e,ite_eq_right (by decide : ¬false=true)] at c
  exact ⟨fun _ lt => (range eq (by decide) lt true).1,
    (range eq (by decide : 7≤24) (by decide : 1<24) true).1,c⟩

end
end VerifierLift.Duo
