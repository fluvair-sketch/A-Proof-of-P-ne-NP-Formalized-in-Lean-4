import VLIndependent
import VLTicketFrame
import VLRetarget

/-! Rewire the genuine closed-prefix rows on the original slots.
Two distinct constraints:
* separate precision forces the genus penalty even with errors;
* Joint.precise alone lets every prescribed history attain qN.
The separate calculation remains valid if both conditions are imposed.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
open VerifierLift.Orbit
open Source (Word)
open Shores (span)
variable {x : Word} {p : Equiv.Perm (SlotX x)} {q : ℕ}

def route (x : Word) (p : Equiv.Perm (SlotX x)) : Run (3*span x) :=
  ⟨⟨1,fun _ => permM p * X x⟩,⟨1,fun _ => X x⟩⟩

theorem targets (x : Word) (p : Equiv.Perm (SlotX x)) :
    (route x p).F = permM p * X x ∧ (route x p).Zhat = X x := by
  constructor
  · change (∑ _ : Fin 1,permM p*X x)=_
    rw [Fin.sum_univ_one]
  · change (∑ _ : Fin 1,X x)=_
    rw [Fin.sum_univ_one]

theorem actual (x : Word) : route x (clock x) = rawRun x := by
  unfold route
  rw [moved_X]
  rfl

def supported (x : Word) (p : Equiv.Perm (SlotX x)) :=
  (profile x).Supports p

def mismatch (x : Word) (p : Equiv.Perm (SlotX x)) := Orbit.length (clock x*p⁻¹)
def load (x : Word) (p : Equiv.Perm (SlotX x)) := DefectBill.excess (route x p)
def genus (x : Word) (p : Equiv.Perm (SlotX x)) := load x p / 2

theorem pay_matrix (x : Word) (p : Equiv.Perm (SlotX x)) :
    DefectBill.change (route x p) = (profile x).frame.D p := by
  rw [DefectBill.change,(targets x p).1,(targets x p).2]
  rfl

theorem clear_route (x : Word) (p : Equiv.Perm (SlotX x)) :
    Determinant.Dyadic 0 (DefectBill.change (route x p)) := by
  rw [DefectBill.change,(targets x p).1,(targets x p).2]
  intro i j
  obtain ⟨a,ha⟩ := integralX x i j
  obtain ⟨b,hb⟩ := integralX x (p i) j
  exact ⟨a-b,by rw [Matrix.sub_apply,Orbit.left,mul_sub,ha,hb,Int.cast_sub]⟩

theorem geometry (hp : supported x p) :
    load x p + count x = Orbit.length p + mismatch x p ∧
    load x p = 2*genus x p ∧
    (load x p=0 ↔ (profile x).frame.D p*(profile x).frame.D p=(profile x).frame.D p) := by
  obtain ⟨eq,⟨g,ge⟩,proj⟩ :=
    (profile x).frame.charges (profile x).intended ((profile x).allow hp)
  have t : load x p=(profile x).frame.extra p := by
    rw [load,DefectBill.excess,pay_matrix]
    rfl
  have m : Orbit.length (profile x).frame.c=count x := (sizes x).2
  rw [m] at eq
  rw [genus,t]
  exact ⟨eq,by omega,proj⟩

theorem full_cycle (hp : supported x p) (full : Orbit.length p=count x) :
    load x p = mismatch x p ∧ (load x p=0 ↔ p=clock x) ∧
    (p≠clock x → 2 ≤ load x p) := by
  have t : load x p=(profile x).frame.extra p := by
    rw [load,DefectBill.excess,pay_matrix]
    rfl
  rw [t]
  exact (profile x).frame.full (profile x).intended ((profile x).allow hp)
    (full.trans (sizes x).2.symm)

theorem ranks_for (hp : supported x p) :
    (1-DefectBill.change (route x p)).rank = 2^(3*span x)-count x + mismatch x p ∧
    (DefectBill.change (route x p)).rank=Orbit.length p := by
  rw [pay_matrix]
  have eq := (profile x).frame.first (profile x).intended ((profile x).allow hp)
  have l : (profile x).frame.Q.rank = 2^(3*span x)-count x := (sizes x).1
  rw [l] at eq
  exact ⟨eq,(profile x).frame.second ((profile x).allow hp)⟩

/-- Simultaneous lower bounds on two separate bills. No identification
of the two implementations is made apart from the shared history. -/
theorem robust_route (hp : supported x p) (hq : 2*(3*span x)+1 ≤ q)
    (u : Book (3*span x)) (same : u.run=route x p) (ok : Separate u q) :
    q*(2^(3*span x)-count x+mismatch x p) ≤ u.first.price q ∧
    q*Orbit.length p ≤ u.second.price q ∧
    q*(2^(3*span x)+2*genus x p) ≤ u.total q := by
  obtain ⟨d1,d2⟩ := (profile x).both hp
  have a : Slender (u.run.Z-u.run.Zhat) := by
    rw [DefectBill.first_eq,same,pay_matrix]
    exact d2
  have b : Slender (u.run.Zhat-u.run.F) := by
    change Slender (DefectBill.change u.run)
    rw [same,pay_matrix]
    exact d1
  have l := robust a u.first hq ok.1
  have r := robust b u.second hq ok.2
  conv_lhs at l => rw [DefectBill.first_eq,same,(ranks_for hp).1]
  have h : (u.run.Zhat-u.run.F).rank=Orbit.length p := by
    change (DefectBill.change u.run).rank=_
    rw [same,(ranks_for hp).2]
  conv_lhs at r => rw [h]
  refine ⟨l,r,?_⟩
  have e := geometry hp
  have le : count x ≤ 2^(3*span x) := by
    rw [← active_card]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have size : 2^(3*span x)+2*genus x p =
      2^(3*span x)-count x+mismatch x p+Orbit.length p := by omega
  rw [size,Nat.mul_add]
  exact Nat.add_le_add l r

theorem realized (hp : supported x p) :
    ∃ u : Book (3*span x), u.run=route x p ∧ DefectBill.Exact u ∧
    ∀ q, Accurate u q ∧ Separate u q ∧
      u.first.price q=q*(2^(3*span x)-count x+mismatch x p) ∧
      u.second.price q=q*Orbit.length p ∧
      u.total q=q*(2^(3*span x)+2*genus x p) := by
  obtain ⟨u,same,ex,c⟩ := DefectBill.optimal (route x p) (clear_route x p)
  refine ⟨u,same,ex,fun q => ?_⟩
  have ok := automatic u ex q
  have acc : Accurate u q := by
    obtain ⟨a,b,l,r⟩ := ex
    constructor
    · intro i j;exact ⟨0,by simp [a,b]⟩
    · intro i j;rw [l,r,add_zero,Matrix.zero_apply,abs_zero];positivity
  obtain ⟨l,r,t,_⟩ := c q
  rw [(ranks_for hp).1] at l
  rw [(ranks_for hp).2] at r
  change u.total q=q*(2^(3*span x)+load x p) at t
  rw [(geometry hp).2.1] at t
  exact ⟨acc,ok,l,r,t⟩

/-- A single source, the same two unmodified histories, two different
precision predicates. Only the first line uses the original predicate alone. -/
theorem prices (s : Weaving.Supply) (hp : supported x p) (hq : 2*(3*span x)+1 ≤ q) :
    IsLeast {a | ∃ u : ArithmeticTransfer.Joint s (span x), u.run=route x p ∧
      u.precise q ∧ u.charge q=a} (q*2^(3*span x)) ∧
    IsLeast {a | ∃ u : ArithmeticTransfer.Joint s (span x), u.run=route x p ∧
      u.precise q ∧ Separate u.toBook q ∧ u.charge q=a} (q*(2^(3*span x)+2*genus x p)) := by
  obtain ⟨v,hv,_,_,_,c⟩ := Retarget.on_source s (route x p) (k:=0) (Nat.zero_le _)
  obtain ⟨u,hu,_,d⟩ := realized hp
  refine ⟨⟨⟨v,hv,(c q).1,(c q).2.2.2.1⟩,?_⟩,
    ⟨⟨LapPrice.joint s u,hu,(d q).1,(d q).2.1,(d q).2.2.2.2⟩,?_⟩⟩
  · rintro _ ⟨a,_,ok,rfl⟩
    exact Window.joint a (by omega) ok
  · rintro _ ⟨a,eq,_,ok,rfl⟩
    exact (robust_route hp hq a.toBook eq ok).2.2

end
end VerifierLift.Loop
