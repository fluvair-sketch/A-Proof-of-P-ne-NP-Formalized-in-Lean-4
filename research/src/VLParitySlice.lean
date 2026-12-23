import ParityCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Cancel monomials by translation, with a different direction allowed
for each summand. The affine constraints S are common to ALL the wires
of an arbitrary circuit. No enumeration of the monomials is required.
-/
namespace VerifierLift.Parity
noncomputable section
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module F V] {S : List (Test V)}
variable {d k : ℕ} {f g : Wire V}

theorem ZeroOn.add {x y : V} (hx : ZeroOn S x) (hy : ZeroOn S y) :
    ZeroOn S (x+y) := by
  intro p hp
  rw [map_add,hx _ hp,hy _ hp,add_zero]

def Atom (S : List (Test V)) (d : ℕ) (f : Wire V) :=
  ∃ L : List (Test V), L.length ≤ d ∧ ∀ x y, ZeroOn S x → ZeroOn S y →
    ZeroOn L y → f (x+y) = f x

inductive Low (S : List (Test V)) (d : ℕ) : Wire V → Prop where
  | term {f : Wire V} (h : Atom S d f) : Low S d f
  | plus {f g : Wire V} (a : Low S d f) (b : Low S d g) : Low S d (f+g)

theorem Low.const (c : F) : Low S d (fun _ => c) :=
  .term ⟨[],Nat.zero_le _,fun _ _ _ _ _ => rfl⟩

theorem Flat.low (h : Flat S f) : Low S 1 f := by
  obtain ⟨l,e⟩ := h
  refine .term ⟨[l],le_rfl,fun x y hx hy h' => ?_⟩
  rw [e _ (hx.add hy),e x hx,map_add,h' l (by simp),add_zero]

theorem Low.linear (l : Test V) : Low S 1 (fun v => l v) :=
  Flat.low ⟨l,by simp⟩

theorem Atom.mul (a : Atom S d f) (b : Atom S k g) : Atom S (d+k) (f*g) := by
  obtain ⟨L,u,h⟩ := a
  obtain ⟨M,v,p⟩ := b
  refine ⟨L++M,by rw [List.length_append];omega,fun x y hx hy hz => ?_⟩
  have le : ZeroOn L y := fun l mem => hz _ (List.mem_append.mpr (Or.inl mem))
  have ri : ZeroOn M y := fun l mem => hz _ (List.mem_append.mpr (Or.inr mem))
  rw [Pi.mul_apply,Pi.mul_apply,h x y hx hy le,p x y hx hy ri]

theorem Low.mul (a : Low S d f) (b : Low S k g) : Low S (d+k) (f*g) := by
  induction a with
  | term u =>
    induction b with
    | term v => exact .term (u.mul v)
    | plus _ _ p q => rw [mul_add];exact .plus p q
  | plus _ _ p q => rw [add_mul];exact .plus p q

theorem Low.sum {J : Type} {v : J → Wire V} (a : ∀ j, Low S d (v j)) (s : Finset J) :
    Low S d (∑ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Low.const 0
  | @insert i s hi ih => rw [Finset.sum_insert hi];exact .plus (a i) ih

theorem Low.prod {J : Type} {v : J → Wire V} (a : ∀ j, Low S d (v j)) (s : Finset J) :
    Low S (s.card*d) (∏ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty];exact Low.const 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (a i).mul ih

private theorem twice (x : V) : x+x = 0 := by
  have e : (1:F)+1 = 0 := by decide
  rw [← one_smul F x,← add_smul,e,zero_smul]

variable {I : Type} [Fintype I] [DecidableEq I]
variable {R : List (Test (I → F))} {p : Wire (I → F)}

def zeroSet (R : List (Test (I → F))) :=
  Finset.univ.filter fun x => ZeroOn R x

theorem Atom.cancel (a : Atom R d p) (room : R.length+d < Fintype.card I) :
    ∑ x ∈ zeroSet R, p x = 0 := by
  obtain ⟨L,len,agree⟩ := a
  have miss : ¬ Detects Set.univ (R++L) := by
    intro all
    have h := independent _ all
    rw [List.length_append] at h
    omega
  unfold Detects at miss
  push Not at miss
  obtain ⟨v,_,hv,ne⟩ := miss
  have v1 : ZeroOn R v := fun l mem => hv _ (List.mem_append.mpr (Or.inl mem))
  have v2 : ZeroOn L v := fun l mem => hv _ (List.mem_append.mpr (Or.inr mem))
  refine Finset.sum_involution (fun x _ => x + v) ?_ ?_ ?_ ?_
  · intro x hx
    rw [agree _ _ (Finset.mem_filter.mp hx).2 v1 v2]
    exact twice _
  · intro x _ _ eq
    exact ne (add_left_cancel (eq.trans (add_zero x).symm))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ZeroOn.add (Finset.mem_filter.mp hx).2 v1⟩
  · intro x _
    rw [add_assoc,twice,add_zero]

theorem Low.cancel (a : Low R d p) (room : R.length+d < Fintype.card I) :
    ∑ x ∈ zeroSet R, p x = 0 := by
  induction a with
  | term h => exact h.cancel room
  | plus _ _ u v => simp only [Pi.add_apply,Finset.sum_add_distrib,u,v,add_zero]

theorem Low.spike (a : Low R d p) (on : p 0 = 1) (off : ∀ x, x ≠ 0 → p x = 0) :
    Fintype.card I ≤ R.length + d := by
  by_contra! room
  have h := a.cancel room
  have hz : 0 ∈ zeroSet R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l _ => map_zero l⟩
  rw [Finset.sum_eq_single_of_mem 0 hz (fun v _ ne => off v ne),on] at h
  exact one_ne_zero h

end
end VerifierLift.Parity
