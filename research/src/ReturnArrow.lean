import OrthCore
import RestrictImage

/-! The precise direction of the two equations in a return. -/
namespace ReturnArrow
open OrthCore GateSelf ProgramGraph FiberReturn
variable {m : ℕ}

theorem no_odd_cycle (C : Prog m) (k : ℕ) : ¬ Walk label (2*k+1) C C :=
  fun h => no_loop C (self_loop_of_odd_walk h)

theorem old_output (C : Prog m) : Free C (label C).out := ⟨C.low,C.alpha,fun _ => rfl⟩

/-- A connected component has two orientations. The opposite one can never
be recovered from the starting vertex's old affine wires. -/
theorem oriented {C D : Prog m} (h : Linked label C D) :
    ((label D).out = (label C).out ∧ (label D).target = (label C).target ∧
      Free C (label D).out) ∨
    (Mutual (label C) (label D) ∧ ¬ Free C (label D).out) := by
  rcases h.swapEq with ⟨ho,ht⟩ | ⟨ho,ht⟩
  · exact Or.inl ⟨ho.symm,ht.symm,ho ▸ old_output C⟩
  · have e : Arrow (label C) (label D) := ht.symm
    exact Or.inr ⟨⟨e,ho⟩,new_read e⟩

/-- This is the proposed contradiction, with the exact additional
transport identified. It is weaker than asking for equality of programs. -/
theorem collapse {C D : Prog m} (h : Arrow (label C) (label D))
    (through_old_wires : Free C (label D).out) : False := new_read h through_old_wires

theorem no_same_output {C D : Prog m} (h : Arrow (label C) (label D)) :
    (label D).out ≠ (label C).out := by
  intro same
  apply no_loop C
  exact Eq.trans same.symm h

/-- In particular, a genuine reverse step can never be given by a decoder
of the starting bit alone. Every function on one bit is affine. -/
theorem bit_decoder (C : Prog m) (f : F → F) :
    Free C (fun u => f ((label C).out u)) := by
  let a : Wire (4+m) := push (f 0) (0 : Vec (4+m))
  let b := f 1 - f 0
  have line (t : F) : f 0 + b * t = f t := by
    rcases (show ∀ z : F, z=0 ∨ z=1 by decide) t with e|e
    · rw [e,mul_zero,add_zero]
    · rw [e,mul_one];unfold b; exact add_sub_cancel _ _
  have eval (x : Vec (4+m)) : Wire.eval (a + b • C.low) x = f 0 + b * Wire.eval C.low x := by
    have ha : Wire.eval a x = f 0 := by simp [a,Wire.eval,Fin.sum_univ_succ]
    rw [← ha]
    simp only [Wire.eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
      Finset.mul_sum,mul_assoc]
  refine ⟨a + b • C.low, b • C.alpha,fun u => ?_⟩
  refine Eq.trans ?_ (line ((label C).out u))
  change readout C.trace _ _ u = f 0 + b * readout C.trace C.low C.alpha u
  simp only [readout,eval,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_assoc,add_assoc]

theorem not_a_decoder {C D : Prog m} (e : Arrow (label C) (label D)) :
    ¬ ∃ f : F → F, ∀ u, f ((label C).out u) = (label D).out u := by
  rintro ⟨f,h⟩
  apply new_read e
  rw [← funext h]
  exact bit_decoder C f

/-- The precise statement obtained when one selector maps into partners and
the projection is a left inverse. No identification of program codes is made. -/
theorem return_map {X Y : Type} (P : X → Prog m) (N : Y → Prog m)
    (R : X → Y) (π : Y → X) (back : IsSection π R)
    (mate : ∀ x, Mutual (label (P x)) (label (N (R x)))) :
    Function.Injective R ∧ (returnMap π R ∘ returnMap π R = returnMap π R) ∧
    ∀ x, Walk label 2 (P x) (P (π (R x))) ∧
      (label (P (π (R x)))).out = (label (N (R x))).target ∧
      (label (P (π (R x)))).out ≠ (label (P x)).target ∧
      ¬ Free (P x) (label (N (R x))).out := by
  refine ⟨RestrictImage.section_injective back,return_idempotent back,fun x => ?_⟩
  rw [back x]
  have h := mate x
  exact ⟨.cons h (.cons ⟨h.2,h.1⟩ (.nil _)),h.2,no_loop _,new_read h.1⟩

/-- If two projected instances are distinct while their formal targets agree,
their actual partner selector cannot factor through the target alone. -/
theorem target_canonical_conflict {X Y : Type} (P : X → Prog m)
    (R : X → Y) (π : Y → X) (back : IsSection π R) {x x' : X} (diff : x ≠ x')
    (eq : (label (P x)).target = (label (P x')).target)
    (same : ∀ u v, (label (P u)).target = (label (P v)).target → R u = R v) : False :=
  diff (RestrictImage.section_injective back (same x x' eq))
end ReturnArrow
