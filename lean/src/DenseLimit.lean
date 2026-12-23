import DenseKey

/-! Matching bounds for independent one-way descriptions of
a clause-aligned prefix, with arbitrary computational power on each
side. The test is the existential property of a disconnected fiber
of the actual public board. Labels concern SAT truth, not syntax. -/
namespace KnotRoundTrip.Next.Dense.Inventory
open Complexity Complexity.SAT BarrierRoundTrip Finset
open scoped Classical
noncomputable section

def extension (s : Bool) (p q : CNF) :=
  NameSwap.panel (CNF.encode (p++q)) ∈ Spot.problem s
def works {A : Type} (s : Bool) (L : ℕ) (f : CNF → A) :=
  ∀ u v : CNF, u.encode.length≤L → v.encode.length≤L → f u=f v →
    ∀ q, extension s u q ↔ extension s v q

theorem sound (s : Bool) (p q : CNF) :
    extension s p q ↔ CNF.encode (p++q)∈SAT.language := Spot.active _ _

def name (L : ℕ) (p : CNF) : ↥(profiles L) :=
  if h : p.encode.length≤L then ⟨_,member h⟩ else ⟨_,member
    (show (CNF.encode []).length≤L from Nat.zero_le _)⟩

theorem upper (L : ℕ) (s : Bool) : works s L (name L) := by
  intro u v a b e q
  rw [name,dite_eq_left a,name,dite_eq_left b] at e
  rw [sound,sound]
  exact equivalent (congrArg Subtype.val e) _

theorem lower {A : Type} [Fintype A] {s : Bool} {L k : ℕ} {f : CNF → A}
    (p : works s L f) (room : side k≤L) :
    2^(bits k) ≤ Fintype.card A := by
  let send := fun u : Table k => f (half u)
  have inj : Function.Injective send := by
    intro u v eq
    have l (w : Table k) := (half_size w).trans_le room
    have t := p (half u) (half v) (l u) (l v) eq (center k++half (neg v))
    rw [sound,sound] at t
    change raw u v∈SAT.language ↔ raw v v∈SAT.language at t
    rw [unequal,unequal] at t
    exact Classical.byContradiction (fun h => t.mp h rfl)
  rw [←many k]
  exact Fintype.card_le_of_injective send inj

theorem width_for {L : ℕ} (h : 48≤L) :
    ∃ k : ℕ, side k≤L ∧ L<144*bits k*Nat.log 2 L := by
  have u : ∃ i : ℕ, L<side (i+1) := by
    refine ⟨L,(Nat.lt_two_pow_self (n:=L)).trans_le ?_⟩
    have m : 0<bytes (L+1) := by unfold bytes;omega
    exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ L)).trans
      (Nat.le_mul_of_pos_right _ m)
  let k := Nat.find u
  have big : L<side (k+1) := Nat.find_spec u
  have pos : 0<k := by
    by_contra! e
    rw [show k=0 by omega,show side (0+1)=48 by decide] at big
    omega
  have a : side k≤L := by
    have n := Nat.find_min u (show k-1<Nat.find u from Nat.sub_lt pos (by decide))
    rw [Nat.sub_add_cancel pos] at n;exact le_of_not_gt n
  have c : k≤Nat.log 2 L :=
    Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.le_mul_of_pos_right _
      (show 0<bytes k by unfold bytes;omega)).trans a)
  have y : bytes (k+1)≤72*k^2 := by
    unfold bytes;nlinarith [show k≤k^2 by nlinarith]
  refine ⟨k,a,big.trans_le ?_⟩
  calc
    side (k+1) ≤ 2^(k+1)*(72*k^2) := Nat.mul_le_mul_left _ y
    _ = 144*bits k*k := by unfold bits;ring
    _ ≤ _ := Nat.mul_le_mul_left _ c

theorem sharp (s : Bool) (L : ℕ) (h : 48≤L) :
    (∃ b : ℕ, b*Nat.log 2 L≤56*L ∧ works s L (name L) ∧
      Fintype.card ↥(profiles L)≤2^b) ∧
    ∀ (A : Type) [Fintype A] (f : CNF → A), works s L f →
      ∀ b : ℕ, Fintype.card A≤2^b → L<144*b*Nat.log 2 L := by
  obtain ⟨b,x,y⟩ := complete L (by omega)
  refine ⟨⟨b,x,upper _ _,by rw [Fintype.card_coe];exact y⟩,?_⟩
  intro A _ f p r cap
  obtain ⟨k,a,t⟩ := width_for h
  have e : bits k≤r := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((lower p a).trans cap)
  exact t.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e))

end
end KnotRoundTrip.Next.Dense.Inventory
