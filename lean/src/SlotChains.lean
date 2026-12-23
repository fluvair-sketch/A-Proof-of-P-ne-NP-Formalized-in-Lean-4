import SlotWinding
import P2Slots

/-! For each address there are two poles. Every live tag supplies
one oriented edge from the initial pole to the terminal pole.
The vertex boundary has coefficients −sum and +sum at those poles.
There are no two-cells. Compute its cycle module over any ring. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section

abbrev Slots := Finset (W × Bool)
def double (E : Slots) := (E.image Prod.fst).filter fun a => (a,false)∈E ∧ (a,true)∈E

theorem twice {E : Slots} {a : W} : a∈double E ↔ (a,false)∈E ∧ (a,true)∈E :=
  mem_filter.trans (and_iff_right_of_imp (fun v => Finset.mem_image.mpr ⟨_,v.1,rfl⟩))

def arcs (E : Slots) (a : W) := {z : ℂ | ∃ b, (a,b)∈E ∧ z∈Set.range (Spot.Ordered.Screen.arc (!b))}

theorem oval_at {E : Slots} {a : W} (h : a∈double E) : arcs E a = oval := by
  obtain ⟨l,r⟩ := twice.mp h
  ext z
  constructor
  · rintro ⟨b,_,t⟩;cases b
    · exact .inl t
    exact .inr t
  rintro (p|p)
  · exact ⟨false,l,p⟩
  exact ⟨true,r,p⟩

theorem plain_at {E : Slots} {a : W} (h : (a,false)∈E) (p : (a,true)∉E) :
    arcs E a=upper := by
  ext z
  constructor
  · rintro ⟨b,v,t⟩;cases b
    · exact t
    exact (p v).elim
  exact fun u => ⟨false,h,u⟩

theorem detects {E : Slots} {a : W} (h : (a,false)∈E) :
    turn (arcs E a) ↔ a∈double E := by
  by_cases p : (a,true)∈E
  · have d := twice.mpr ⟨h,p⟩
    rw [oval_at d];exact iff_of_true unit_turn d
  rw [plain_at h p];exact iff_of_false no_turn (fun v => p (twice.mp v).2)

variable (R : Type) [CommRing R]

def cycles (E : Slots) : Submodule R ((W × Bool) → R) where
  carrier := {v | (∀ p∉E, v p=0) ∧ ∀ a, v (a,false)+v (a,true)=0}
  zero_mem' := ⟨fun _ _ => rfl,fun _ => zero_add _⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨s,t⟩
    refine ⟨fun p h => by simp [a p h,s p h],fun p => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_add_add_comm,b,t,zero_add]
  smul_mem' := by
    rintro c x ⟨a,b⟩
    refine ⟨fun p h => by simp [a p h],fun p => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,←smul_add,b,smul_zero]

variable {E : Slots}
def coordinate (x : ↥(double E) → R) (a : W) :=
  if h : a∈double E then x ⟨a,h⟩ else 0
def chain (x : ↥(double E) → R) : cycles R E := by
  refine ⟨fun p => if p.2 then -(coordinate R x p.1) else coordinate R x p.1,?_,?_⟩
  · rintro ⟨a,b⟩ h
    have no : a∉double E := fun p => h (by cases b;exact (twice.mp p).1;exact (twice.mp p).2)
    simp [coordinate,no]
  intro a;simp

def coordinates (E : Slots) : (cycles R E) ≃ₗ[R] (↥(double E) → R) where
  toFun v a := v.val (a.val,false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := chain R
  right_inv := by
    intro x
    funext a
    simp [chain,coordinate,a.property]
  left_inv := by
    rintro ⟨v,h,t⟩
    apply Subtype.ext
    funext p
    obtain ⟨a,b⟩ := p
    have e : v (a,true)= -v (a,false) := eq_neg_of_add_eq_zero_right (t a)
    by_cases u : a∈double E
    · cases b <;> simp [chain,coordinate,u,e]
    have l : v (a,false)=0 := by
      by_cases p : (a,false)∈E
      · have k := h (a,true) (fun g => u (twice.mpr ⟨p,g⟩))
        simpa only [k,add_zero] using t a
      exact h _ p
    cases b <;> simp [chain,coordinate,u,e,l]

def beta (E : Slots) := Module.finrank ℚ (cycles ℚ E)
theorem betti (E : Slots) : beta E=(double E).card := by
  rw [beta,(coordinates ℚ E).finrank_eq,Module.finrank_pi,Fintype.card_coe]

end
end KnotRoundTrip.Next.SlotSpace
