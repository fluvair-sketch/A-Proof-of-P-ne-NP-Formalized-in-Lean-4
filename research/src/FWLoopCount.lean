import FWWeftEnd

/-! Two independently requested states can be transmitted on one crossed
    pair of signals, paying for the two sets of external observations.
    Extending the decoder from even masks to all masks costs one bit. -/
namespace FinalWeave.LoopCount
open PNP.Replay (Slot)
open Paid (Vec)
open Mask (mass F)
noncomputable section

variable {E b k : ℕ} {L R Y Z : Type} [AddCommGroup L] [AddCommGroup R]

private def put (E : ℕ) (x : F) : Vec E :=
  fun i => if i=(⟨0,Nat.two_pow_pos E⟩ : Slot E) then x else 0

private def even (x : Vec E) := x - put E (mass x)

private theorem balanced (x : Vec E) : mass (even x)=0 := by
  have back (u : F) : mass (put E u)=u := by
    let i : Slot E := ⟨0,Nat.two_pow_pos E⟩
    rw [mass,Finset.sum_eq_single i]
    · exact ite_eq_left rfl
    · intro j _ h
      exact ite_eq_right h
    · exact fun h => (h (Finset.mem_univ _)).elim
  unfold even mass
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (back _).symm

private theorem recover {x y : Vec E} (same : mass x=mass y) (eq : even x=even y) :
    x=y := by
  unfold even at eq
  rw [same] at eq
  exact sub_left_injective eq

/-- The two tag types may be different and neither signal range need be finite. -/
theorem product_bound [Fintype Y] [Fintype Z]
    (A : Vec E →+ L) (B : Vec E →+ R) (cross : Angle.Cross A B)
    (sideA : Vec E → Y) (sideB : Vec E → Z)
    (left : ∀ x y, A x=A y → sideA x=sideA y → x=y)
    (right : ∀ x y, B x=B y → sideB x=sideB y → x=y) :
    Fintype.card (Vec E) ≤ Fintype.card Y * Fintype.card Z := by
  choose mix a c using cross
  let send : (Vec E × Vec E) → Vec E × (Y × Z) :=
    fun p => (mix p.1 p.2,sideA p.1,sideB p.2)
  have inj : Function.Injective send := by
    rintro ⟨x,y⟩ ⟨u,v⟩ same
    obtain ⟨eq,f⟩ := Prod.mk.inj same
    obtain ⟨p,r⟩ := Prod.mk.inj f
    have l : A x=A u :=
      (a x y).symm.trans ((congrArg A eq).trans (a u v))
    have h : B y=B v :=
      (c x y).symm.trans ((congrArg B eq).trans (c u v))
    exact Prod.ext (left _ _ l p) (right _ _ h r)
  have size := Fintype.card_le_of_injective send inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod] at size
  exact Nat.le_of_mul_le_mul_left size (Fintype.card_pos_iff.mpr ⟨0⟩)

theorem bound [Fintype Y] [Fintype Z]
    (A : Vec E →+ L) (B : Vec E →+ R) (cross : Angle.Cross A B)
    (tag : Vec E → Y) (extra : Vec E → Z)
    (left : ∀ x y, mass x=0 → mass y=0 → A x=A y → tag x=tag y → extra x=extra y → x=y)
    (right : ∀ x y, mass x=0 → mass y=0 → B x=B y → tag x=tag y → extra x=extra y → x=y) :
    2^(2^E) ≤ (2 * Fintype.card Y * Fintype.card Z)^2 := by
  let side : Vec E → (F × Y) × Z := fun x => ((mass x,tag (even x)),extra (even x))
  have lift {U : Type} [AddCommGroup U] (D : Vec E →+ U)
      (law : ∀ x y, mass x=0 → mass y=0 → D x=D y → tag x=tag y → extra x=extra y → x=y)
      (x y : Vec E) (obs : D x=D y) (same : side x=side y) : x=y := by
    have eq : mass x=mass y := congrArg (fun p => p.1.1) same
    have e : D (even x)=D (even y) := by rw [even,even,map_sub,map_sub,eq,obs]
    exact recover eq (law _ _ (balanced _) (balanced _) e
      (congrArg (fun p => p.1.2) same) (congrArg Prod.snd same))
  have size := product_bound A B cross side side (lift A left) (lift B right)
  simpa [Vec,Slot,F,Fintype.card_prod,ZMod.card,sq] using size

theorem bits (A : Vec E →+ L) (B : Vec E →+ R) (cross : Angle.Cross A B)
    (tag : Vec E → Fin b → Bool) (extra : Vec E → Fin k → Bool)
    (left : ∀ x y, mass x=0 → mass y=0 → A x=A y → tag x=tag y → extra x=extra y → x=y)
    (right : ∀ x y, mass x=0 → mass y=0 → B x=B y → tag x=tag y → extra x=extra y → x=y) :
    2^E ≤ 2*(1+b+k) := by
  have cap := bound A B cross tag extra left right
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at cap
  have width : (2:ℕ) * 2^b * 2^k = 2^(1+b+k) := by rw [pow_add,pow_add,pow_one]
  rw [width,←pow_mul,Nat.mul_comm (1+b+k)] at cap
  exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp cap

end
end FinalWeave.LoopCount
#print axioms FinalWeave.LoopCount.product_bound
#print axioms FinalWeave.LoopCount.bound
#print axioms FinalWeave.LoopCount.bits
