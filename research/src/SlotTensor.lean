import SlotSlices
import WidthBills
import DefectCore

/-!
A fixed pair of 19-dimensional ports. The third port is a candidate,
or one of two calibration labels. No SAT decision enters its definition.
-/
namespace VerifierLift
noncomputable section
open scoped Classical
open DefectTensor (tags gap)
abbrev Carrier := Port (Fin 17) Unit
abbrev Choice (U : Type) := Bool ⊕ U
variable {U : Type}

theorem size19 : Fintype.card Carrier = 19 := by
  simp [Carrier,Port]

theorem size40 : Fintype.card (Rows (Fin 17) Unit) = 40 := by
  rw [rows_size,size19]
  simp

def signal (V : U → Prop) : Choice U → ℝ
  | .inl _ => 0
  | .inr w => if V w then 1 else 0

theorem slot_link (V : U → Prop) (w : U) :
    signal V (.inr w) = 1 - gap (V w) ∧
    (tags (V w) true).card = 19 + (if V w then 1 else 0) := by
  rw [DefectTensor.gap_eq,(DefectTensor.counts _).2]
  by_cases h : V w <;> norm_num [signal,h]

def tensor (V : U → Prop) : Tensor Carrier (Choice U)
  | .inl false => 1
  | .inl true => pin (Fin 17) Unit
  | .inr w => if V w then swapM (Fin 17) Unit else 1

theorem candidate_full (V : U → Prop) (w : U) :
    (tensor V (.inr w)).rank = 19 ∧ tensor V (.inr w) * tensor V (.inr w) = 1 := by
  rw [tensor]
  split
  · exact ⟨rank_swap.trans size19,swap_square⟩
  · exact ⟨Matrix.rank_one.trans size19,one_mul _⟩

def spike (i : Carrier) (j : Carrier) : ℝ := if i = j then 1 else 0
def arm : Carrier → ℝ
  | .inl _ => 0
  | .inr _ => 1

def coef (V : U → Prop) (i : Carrier) : Choice U → ℝ
  | .inl false => 1
  | .inl true => if head i then 1 else 0
  | .inr w => 1 - 2 * arm i * signal V (.inr w)

def baseT (V : U → Prop) := ∑ i, pureT (spike i) (spike i) (coef V i)
def extra (V : U → Prop) := pureT arm arm (signal V)

theorem base_entry (V : U → Prop) (z : Choice U) (i j : Carrier) :
    baseT V z i j = if i = j then coef V i z else 0 := by
  rw [baseT,Finset.sum_apply,Matrix.sum_apply,Finset.sum_eq_single i]
  · by_cases e : i = j <;> simp [pureT,spike,e]
  · intro k _ ne
    simp [pureT,spike,ne]
  · simp

theorem split_tensor (V : U → Prop) : tensor V = baseT V + extra V := by
  funext z
  ext i j
  rw [Pi.add_apply,Matrix.add_apply,base_entry]
  rcases z with (_|_)|w
  · simp [tensor,extra,pureT,signal,coef,Matrix.one_apply]
  · by_cases e : i = j <;> simp [tensor,pin,extra,pureT,signal,coef,e]
  · by_cases h : V w
    · rcases i with i|⟨⟨⟩,s⟩ <;> rcases j with j|⟨⟨⟩,t⟩
      · simp [tensor,h,swapM,exchange,extra,pureT,arm,coef,signal]
      · simp [tensor,h,swapM,exchange,extra,pureT,arm]
      · simp [tensor,h,swapM,exchange,extra,pureT,arm]
      · cases s <;> cases t <;>
          norm_num [tensor,h,swapM,exchange,extra,pureT,arm,coef,signal]
    · simp [tensor,h,extra,pureT,signal,coef,Matrix.one_apply]

theorem base_width (V : U → Prop) : Width (baseT V) 19 := by
  have h := width_indexed spike spike (coef V)
  rw [size19] at h
  exact h

def flag (V : U → Prop) : ℕ := if ∃ w, V w then 1 else 0
def optimum (V : U → Prop) := 19 + flag V

theorem extra_width (V : U → Prop) : Width (extra V) (flag V) := by
  by_cases e : ∃ w, V w
  · rw [flag,ite_eq_left e]
    exact width_one _ _ _
  · have z : extra V = 0 := by
      funext w
      ext i j
      cases w with
      | inl _ => simp [extra,pureT,signal]
      | inr w => simp [extra,pureT,signal,show ¬ V w from fun h => e ⟨w,h⟩]
    rw [z,flag,ite_eq_right e]
    exact width_zero

theorem base_grid (V : U → Prop) : OnGrid 1 1 (baseT V) := by
  intro z i j
  rw [base_entry]
  split
  · rcases z with (_|_)|w
    · exact ⟨1,by simp [coef]⟩
    · by_cases h : head i
      · exact ⟨1,by simp [coef,h]⟩
      · exact ⟨0,by simp [coef,h]⟩
    · rcases i with d|p
      · exact ⟨1,by simp [coef,arm]⟩
      · by_cases h : V w
        · exact ⟨-1,by norm_num [coef,arm,signal,h]⟩
        · exact ⟨1,by simp [coef,arm,signal,h]⟩
  · exact grid_zero _ _

theorem extra_grid (V : U → Prop) : OnGrid 1 1 (extra V) := by
  intro z i j
  cases i <;> cases j
  · exact ⟨0,by simp [extra,pureT,arm]⟩
  · exact ⟨0,by simp [extra,pureT,arm]⟩
  · exact ⟨0,by simp [extra,pureT,arm]⟩
  rcases z with c|w
  · exact ⟨0,by simp [extra,pureT,signal]⟩
  by_cases h : V w
  · exact ⟨1,by simp [extra,pureT,arm,signal,h]⟩
  · exact ⟨0,by simp [extra,pureT,signal,h]⟩

/-- A single replacement works at every precision. -/
theorem realize (V : U → Prop) :
    ∃ u : Joint (tensor V), u.F = 0 ∧ u.Z = extra V ∧
      ∀ q, u.precise q ∧ u.first.price q = q*19 ∧ u.second.price q = q*flag V ∧
        u.cost q = q * optimum V :=
  exact_pair (split_tensor V) (base_width V) (extra_width V) (base_grid V) (extra_grid V)

theorem exact_CP (V : U → Prop) : IsLeast {r | Width (tensor V) r} (optimum V) := by
  constructor
  · exact (split_tensor V).symm ▸ (base_width V).add (extra_width V)
  intro r fac
  unfold optimum flag
  split
  · next yes =>
      obtain ⟨w,hw⟩ := yes
      have h := active_width (T:=tensor V) (a:=.inl false) (b:=.inl true) (c:=.inr w)
        rfl rfl (by simp [tensor,hw]) fac
      simpa only [size19,Fintype.card_unit] using h
  · have h := (single (I:=Carrier) (W:=Choice U) (.inl false)).cap fac
    change (1 : Matrix Carrier Carrier ℝ).rank ≤ 1*r at h
    simpa only [Matrix.rank_one,size19,one_mul,add_zero] using h

theorem window {q : ℕ} (hq : 15 ≤ q) :
    (Fintype.card (Rows (Fin 17) Unit) : ℝ)^2 * (3 * (1/2^q)) ≤ 1/4 ∧
    (Fintype.card Carrier : ℝ)^2 * (1 * (1/2^q)) ≤ 1/4 := by
  have small : (1 : ℝ)/2^q ≤ 1/2^15 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hq)
  rw [size40,size19]
  norm_num at small
  constructor <;> norm_num <;> linarith only [small]

theorem exact_price (V : U → Prop) {q : ℕ} (hq : 15 ≤ q) :
    IsLeast {k | Pay (tensor V) q k} (q * optimum V) := by
  constructor
  · obtain ⟨u,_,_,h⟩ := realize V
    exact ⟨u,(h q).1,(h q).2.2.2⟩
  rintro k ⟨u,good,rfl⟩
  unfold optimum flag
  split
  · next yes =>
      obtain ⟨w,hw⟩ := yes
      have h := active_cost (T:=tensor V) (a:=.inl false) (b:=.inl true) (c:=.inr w)
        rfl rfl (by simp [tensor,hw]) (window hq).1 u good
      simpa only [size19,Fintype.card_unit] using h
  · have h := (single (I:=Carrier) (W:=Choice U) (.inl false)).lower
      (T:=tensor V) rfl (window hq).2 u good
    change q * Fintype.card Carrier ≤ 1 * u.cost q at h
    simpa only [size19,one_mul,add_zero] using h

theorem maximum_slots [Nonempty U] (V : U → Prop) :
    IsGreatest (Set.range fun w => (tags (V w) true).card) (optimum V) := by
  by_cases h : ∃ w, V w
  · obtain ⟨w,hw⟩ := h
    rw [optimum,flag,ite_eq_left (show ∃ w, V w from ⟨w,hw⟩)]
    refine ⟨⟨w,by change (tags (V w) true).card = _; rw [(slot_link V w).2,ite_eq_left hw]⟩,?_⟩
    rintro _ ⟨z,rfl⟩
    change (tags (V z) true).card ≤ _
    rw [(slot_link V z).2]
    split <;> decide
  · have same (w : U) : (tags (V w) true).card = 19 := by
      rw [(slot_link V w).2,ite_eq_right (show ¬ V w from fun hw => h ⟨w,hw⟩)]
    rw [optimum,flag,ite_eq_right h]
    exact ⟨⟨Classical.arbitrary U,same _⟩,by rintro _ ⟨w,rfl⟩; exact (same w).le⟩

end
end VerifierLift
