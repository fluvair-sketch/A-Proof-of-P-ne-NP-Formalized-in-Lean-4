import UPath

/-! The stabilizer of the five reference colours is trivial.
Balanced tests on all other strands select exactly the intended conjugacy
orbit, together with a set of commuting backgrounds. -/
namespace KnotRoundTrip.Next.Universal.Frame

theorem prod {a b c : S} (p : joins a c) (q : joins b c) : joins (a*b) c := by
  unfold joins at *
  rw [mul_assoc,q,←mul_assoc,p,mul_assoc]

theorem cancel {a b c : S} (p : joins (a*b) c) (q : joins b c) : joins a c := by
  unfold joins at *
  exact mul_right_cancel (b:=b) (show a*c*b=c*a*b by
    rw [mul_assoc,← q,← mul_assoc,p,mul_assoc])

theorem mult (g x y : S) : conj g (x*y)=conj g x*conj g y := by unfold conj;group
theorem triple (g x : S) : conj g (x^3)=(conj g x)^3 := by
  rw [pow_succ,pow_two,pow_succ,pow_two,mult,mult]

theorem transfer (g x y : S) : joins (conj g x) (conj g y) ↔ joins x y := by
  unfold joins
  rw [← mult,← mult]
  exact ⟨fun e => by simpa only [undo] using congrArg (conj g⁻¹) e,congrArg _⟩

theorem transported {x : S} (h : Active x) (g : S) : Active (conj g x) := by
  obtain ⟨a,b,ne,rfl⟩ := h
  exact ⟨g a,g b,g.injective.ne ne,mapped _ _ _⟩

theorem valid_move {r : Ref} (v : Valid r) (g : S) : Valid (fun i => conj g (r i)) := by
  rcases v with ⟨t0,h0,h1,h2,h3,h4,h5,c0,c1,c2,c3,c4,c5⟩
  constructor
  · exact fun i => transported (t0 _) g
  all_goals simp only [← mult,← triple,transfer];assumption

theorem ends (p : S) (a b : V) (ne : a≠b) (e : joins p (t a b)) :
    (p a=a ∨ p a=b) ∧ (p b=a ∨ p b=b) := by
  have z (i : V) : t a b (p i) = p (t a b i) :=
    congrArg (fun g : S => g i) (show t a b*p=p*t a b from symm e)
  have za := z a
  have zb := z b
  unfold t at za zb
  rw [Equiv.swap_apply_left] at za
  rw [Equiv.swap_apply_right] at zb
  exact ⟨(Equiv.swap_apply_ne_self_iff.mp (za.trans_ne (p.injective.ne ne.symm))).2,
    (Equiv.swap_apply_ne_self_iff.mp (zb.trans_ne (p.injective.ne ne))).2⟩

theorem central (p : S) (h : ∀ i, joins p (ref i)) : p=1 := by
  obtain ⟨a,b⟩ := ends p 0 1 (by decide) (h 0)
  obtain ⟨c,d⟩ := ends p 1 2 (by decide) (h 1)
  obtain ⟨e,f⟩ := ends p 2 3 (by decide) (h 2)
  obtain ⟨g,l⟩ := ends p 3 4 (by decide) (h 3)
  obtain ⟨k,r⟩ := ends p 4 5 (by decide) (h 4)
  have fix₁ : p 1=1 := b.resolve_left fun y => by rw [y] at c;revert c;decide
  have fix₂ : p 2=2 := d.resolve_left fun y => by rw [y] at e;revert e;decide
  have fix₃ : p 3=3 := f.resolve_left fun y => by rw [y] at g;revert g;decide
  have fix₄ : p 4=4 := l.resolve_left fun y => by rw [y] at k;revert k;decide
  have fix₀ : p 0=0 := a.resolve_right fun y =>
    (by decide : (0:V)≠1) (p.injective (y.trans fix₁.symm))
  have fix₅ : p 5=5 := r.resolve_left fun y =>
    (by decide : (5:V)≠4) (p.injective (y.trans fix₄.symm))
  apply Equiv.ext
  intro i
  fin_cases i
  · exact fix₀
  · exact fix₁
  · exact fix₂
  · exact fix₃
  · exact fix₄
  · exact fix₅

theorem faithful (p q : S) (h : ∀ i, conj p (ref i)=conj q (ref i)) : p=q := by
  have e : p⁻¹*q=1 := central _ (fun i => (fix _ _).mp (by rw [← nest,← h,undo]))
  exact (inv_mul_eq_one.mp e)

theorem pin (p x : S) (i : Fin 5)
    (h : ∀ j, joins (x*conj p (ref i)) (conj p (ref j))) : x=conj p (ref i) := by
  let y := conj p⁻¹ (x*conj p (ref i))
  have t : y=1 := central _ fun j => by
    have z := (transfer p⁻¹ _ _).mpr (h j)
    rw [undo] at z
    exact z
  have e : x*conj p (ref i)=1 := by
    have r := congrArg (conj p) t
    unfold y at r
    rw [nest,mul_inv_cancel] at r
    simpa only [conj,one_mul,inv_one,mul_one,mul_inv_cancel] using r
  apply mul_right_cancel (b:=conj p (ref i))
  rw [e,square (transported (reference.tag i) p)]

end KnotRoundTrip.Next.Universal.Frame
