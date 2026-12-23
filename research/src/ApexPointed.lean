import ApexTriangle
import ApexCircle

/-! The full spaces all contract. Removing just their common
zero vertex gives a homotopy invariant of this *pointed* pair.
We normalize the mass without changing the support. -/
namespace KnotRoundTrip.Next.Shore.Apex
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {m s t h x y l : Bool} {a : TotalAssignment}

open unitInterval
open scoped ContinuousMap

variable {p : Point}
def away (m s : Bool) : Set Point := {p | p∈body m s ∧ p≠0}

theorem pos (h : p∈away m s) : 0<mass p := by
  rcases p with ⟨t,g,x,y,l⟩
  obtain ⟨⟨⟨a,b,c,d,e⟩,_⟩,q⟩ := h
  simp only [mass]
  by_contra! k
  exact q (show (t,g,x,y,l)=(0,0,0,0,0) by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      dsimp only <;> linarith)
theorem lifted (h : p∈link m s) : p∈away m s := by
  refine ⟨sits h,fun e => ?_⟩
  have v := h.2.1
  simp [e,mass] at v
def retract (p : Point) := scale (mass p)⁻¹ p
theorem returns_link (h : p∈away m s) : retract p∈link m s :=
  ⟨scales h.1.1 (inv_nonneg.mpr (pos h).le),
    (amount _ _).trans (inv_mul_cancel₀ (pos h).ne'),inherit h.1.2.2 _⟩
theorem fixed (h : p∈link m s) : retract p=p := by simp [retract,h.2.1,scale]

def slide (t : ℝ) (p : Point) := scale ((1-t)+t*(mass p)⁻¹) p
theorem allowed (h : p∈away m s) (t : I) : slide t.val p∈away m s := by
  have y := returns_link h
  have v := (sits y).2.1
  have c := sub_nonneg.mpr t.2.2
  let k := (1-t.val)+t.val*(mass p)⁻¹
  have k₀ : 0<k := by
    have y := inv_pos.mpr (pos h)
    rcases t.2.1.eq_or_lt with e|e
    · simp [k,←e]
    exact add_pos_of_nonneg_of_pos c (mul_pos e y)
  have b (x : ℝ) (d : x≤1) (u : (mass p)⁻¹*x≤1) : k*x≤1 := by
    have g := add_le_add (mul_le_mul_of_nonneg_left d c) (mul_le_mul_of_nonneg_left u t.2.1)
    unfold k
    linarith
  obtain ⟨r,s,l,x,j⟩ := h.1.2.1
  refine ⟨⟨scales h.1.1 k₀.le,⟨b _ r v.1,b _ s v.2.1,b _ l v.2.2.1,
    b _ x v.2.2.2.1,b _ j v.2.2.2.2⟩,inherit h.1.2.2 _⟩,?_⟩
  intro e
  have w : 0<mass (slide t.val p) := by rw [slide,amount];exact mul_pos k₀ (pos h)
  simp [e,mass] at w

theorem mass_c : Continuous mass := by unfold mass;fun_prop
def toLink (m s : Bool) : C(↥(away m s),↥(link m s)) := by
  have e : Continuous (fun x : ↥(away m s) => (mass x.val)⁻¹) :=
    (mass_c.comp continuous_subtype_val).inv₀ (fun x => (pos x.2).ne')
  exact ⟨fun x => ⟨retract x.val,returns_link x.2⟩,by
    apply Continuous.subtype_mk;unfold retract scale;fun_prop⟩
def fromLink (m s : Bool) : C(↥(link m s),↥(away m s)) :=
  ⟨fun x => ⟨x.val,lifted x.2⟩,continuous_subtype_val.subtype_mk _⟩

def equivalence (m s : Bool) : ↥(away m s) ≃ₕ ↥(link m s) where
  toFun := toLink m s
  invFun := fromLink m s
  left_inv := by
    symm
    have f : Continuous (fun x : I×↥(away m s) => (mass x.2.val)⁻¹) :=
      (mass_c.comp (continuous_subtype_val.comp continuous_snd)).inv₀ (fun x => (pos x.2.2).ne')
    exact Flags.sweep (fun x : I×↥(away m s) => slide x.1.val x.2.val)
      (by unfold slide scale;fun_prop)
      (fun x => allowed x.2.2 x.1) (fun _ => by simp [slide,scale])
      (fun x => by change slide (1:ℝ) x.val=retract x.val;simp [slide,retract])
  right_inv := by
    have e : (toLink m s).comp (fromLink m s)=ContinuousMap.id _ :=
      ContinuousMap.ext fun p => Subtype.ext (fixed p.2)
    rw [e]

def loop : Strict ≃ₕ Ring := reduction.trans radial.toHomotopyEquiv
theorem strict : ¬ContractibleSpace Strict :=
  fun h => essential (loop.contractibleSpace_iff.mp h)
theorem classify (m s : Bool) :
    ContractibleSpace ↥(link m s) ↔ ¬(m=true ∧ s=true) := by
  refine ⟨?_,full⟩
  rintro k ⟨rfl,rfl⟩
  exact strict k
theorem projective (m s : Bool) :
    ContractibleSpace ↥(away m s) ↔ ¬(m=true ∧ s=true) :=
  (equivalence m s).contractibleSpace_iff.trans (classify _ _)

end
end KnotRoundTrip.Next.Shore.Apex
