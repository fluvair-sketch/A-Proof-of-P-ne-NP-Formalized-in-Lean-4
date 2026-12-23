import UGate
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-! The five reference strands form a path of transpositions in S₆,
up to simultaneous conjugation, unless they all commute.
Here are the local statements used to recover its vertices. -/
namespace KnotRoundTrip.Next.Universal.Frame
abbrev V := Fin 6
def Active (p : S) := ∃ a b : V, a≠b ∧ p=t a b
def joins (p q : S) := p*q=q*p
theorem symm {p q : S} (e : joins p q) : joins q p := Eq.symm e
theorem self (p : S) : joins p p := rfl
theorem inv {p : S} (a : Active p) : p⁻¹=p := by
  obtain ⟨x,y,_,rfl⟩ := a
  rfl
theorem square {p : S} (a : Active p) : p*p=1 :=
  (congrArg (fun x => p*x) (inv a).symm).trans (mul_inv_cancel p)
theorem rev (a b : V) : t a b=t b a := Equiv.swap_comm _ _
theorem mapped (p : S) (a b : V) : conj p (t a b)=t (p a) (p b) := by
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := p.surjective i
  change p (t a b (p⁻¹ (p j)))=t (p a) (p b) (p j)
  rw [show p⁻¹ (p j)=j from p.symm_apply_apply j]
  by_cases u : j=a
  · subst j;simp [t]
  by_cases v : j=b
  · subst j;simp [t]
  unfold t
  rw [Equiv.swap_apply_of_ne_of_ne u v,
    Equiv.swap_apply_of_ne_of_ne (p.injective.ne u) (p.injective.ne v)]
theorem fix (p q : S) : conj p q=q ↔ joins p q := mul_inv_eq_iff_eq_mul
theorem alone {a b c d : V} (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) :
    joins (t a b) (t c d) := by
  apply (fix _ _).mp
  rw [mapped]
  unfold t
  rw [Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm,Equiv.swap_apply_of_ne_of_ne ad.symm bd.symm]

theorem touch {a b c : V} (ab : a≠b) (bc : b≠c) (ac : a≠c) :
    ¬joins (t a b) (t b c) := by
  intro e
  have h := congrArg (fun f : S => f b) (show t a b*t b c=t b c*t a b from e)
  change t a b (t b c b)=t b c (t a b b) at h
  unfold t at h
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm,
    Equiv.swap_apply_of_ne_of_ne ab ac] at h
  exact ac h.symm

theorem split {a b c d : V} (ab : a≠b) (cd : c≠d)
    (h : joins (t a b) (t c d)) (ne : t a b≠t c d) :
    a≠c ∧ a≠d ∧ b≠c ∧ b≠d := by
  have no (x y z : V) (u : x≠y) (v : x≠z) (g : joins (t x y) (t x z)) (r : t x y≠t x z) : False := by
    have f : y≠z := fun e => r (e ▸ rfl)
    rw [rev x y] at g
    exact touch u.symm v f g
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl;exact no _ _ _ ab cd h ne
  · rintro rfl;rw [rev c a] at h ne;exact no _ _ _ ab cd.symm h ne
  · rintro rfl;rw [rev a b] at h ne;exact no _ _ _ ab.symm cd h ne
  · rintro rfl;rw [rev a b,rev c b] at h ne;exact no _ _ _ ab.symm cd.symm h ne

theorem share {a b : V} {p : S} (z : Active p) (h : ¬joins (t a b) p) :
    ∃ c, a≠c ∧ b≠c ∧ (p=t a c ∨ p=t b c) := by
  obtain ⟨c,d,cd,rfl⟩ := z
  by_cases e : a=c
  · subst c
    exact ⟨d,cd,fun f => by subst d;exact h (self _),.inl rfl⟩
  by_cases y : a=d
  · subst d
    exact ⟨c,cd.symm,fun f => by subst c;rw [rev b a] at h;exact h (self _),.inl (rev _ _)⟩
  by_cases w : b=c
  · subst c
    exact ⟨d,y,cd,.inr rfl⟩
  by_cases k : b=d
  · subst d
    exact ⟨c,e,cd.symm,.inr (rev _ _)⟩
  exact (h (alone e y w k)).elim

theorem start {p q : S} (a : Active p) (b : Active q) (h : ¬joins p q) :
    ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ p=t x y ∧ q=t y z := by
  obtain ⟨u,v,uv,rfl⟩ := a
  obtain ⟨s,us,vs,w|w⟩ := share b h
  · exact ⟨v,u,s,uv.symm,vs,us,rev _ _,w⟩
  exact ⟨u,v,s,uv,us,vs,rfl,w⟩

theorem more {a b c : V} {r : S} (ab : a≠b)
    (z : Active r) (g : joins (t a b) r) (d : t a b≠r) (h : ¬joins (t b c) r) :
    ∃ u, a≠u ∧ b≠u ∧ c≠u ∧ r=t c u := by
  obtain ⟨u,bu,cu,v|v⟩ := share z h
  · subst r
    exact ((split ab bu g d).2.2.1 rfl).elim
  · subst r
    exact ⟨u,(split ab cu g d).2.1,bu,cu,rfl⟩

theorem cube {p q : S} (a : Active p) (b : Active q) (e : joins p q) :
    (p*q)^3=p*q := by
  have two : (p*q)^2=1 := by
    rw [pow_two,mul_assoc,← mul_assoc q p q,show q*p=p*q from symm e,
        mul_assoc p q q,square b,mul_one,square a]
  rw [show 3=2+1 from rfl,pow_succ,two,one_mul]

theorem propagate {p q r : S} (b : Active q) (c : Active r) (far : joins p r)
    (test : joins p ((q*r)^3)) (h : joins q r) : joins p q := by
  rw [cube b c h] at test
  exact mul_right_cancel (b:=r) (show p*q*r=q*p*r by
    rw [mul_assoc,show p*(q*r)=q*r*p from test,mul_assoc q r p,
      show r*p=p*r from symm far,← mul_assoc])

end KnotRoundTrip.Next.Universal.Frame
