import SlimHeader

/-! A fixed four-way split on the two high-address flags. The
original two slots are still ordered. Their values are not merged. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

variable {R S B : Check D}

def Under (D : TMDesc) (w k : ℕ) (R S : Check D) :=
  ∃ G : BoolFormula, legal (Coast.Native.width w) G ∧ G.size≤k ∧
    ∀ t m a v, NativeFits w t m a → R t m a v →
      (G.eval (atBit (query D w t m a v))=true ↔ S t m a v)

def sum (x y : ℕ) := 2*x+2*y+4
theorem branch (h : Tests D w k B) [∀ t m a v, Decidable (B t m a v)]
    (q : ∀ b : Bool, Under D w j (fun t m a v => R t m a v ∧ decide (B t m a v)=b) S) :
    Under D w (sum k j) R S := by
  obtain ⟨x,u,p,z⟩ := h
  obtain ⟨y,t,b,r⟩ := q true
  obtain ⟨d,c,f,g⟩ := q false
  refine ⟨disj (conj x y) (conj (neg x) d),?_,?_,fun i m a v e h => ?_⟩
  · intro i l
    simp only [BoolFormula.vars,Finset.mem_union] at l
    exact l.elim (fun s => s.elim (u _) (t _)) (fun s => s.elim (u _) (c _))
  · simp only [sum,BoolFormula.size];omega
  by_cases l : B i m a v
  · simpa only [BoolFormula.eval,(z _ _ _ _ e).mpr l,Bool.not_true,
      Bool.false_and,Bool.true_and,Bool.or_false] using r _ _ _ _ e ⟨h,decide_eq_true l⟩
  have fail := Bool.eq_false_iff.mpr (mt (z _ _ _ _ e).mp l)
  simpa only [BoolFormula.eval,fail,Bool.not_false,Bool.true_and,Bool.false_and,Bool.false_or] using
    g _ _ _ _ e ⟨h,decide_eq_false l⟩

theorem close (h : Tests D w k R) (q : Under D w j R S) :
    Tests D w (k+j+1) (fun t m a v => R t m a v ∧ S t m a v) := by
  obtain ⟨x,u,p,z⟩ := h
  obtain ⟨y,t,b,r⟩ := q
  refine ⟨conj x y,?_,?_,fun i m a v e => ?_⟩
  · intro i l
    rw [BoolFormula.vars,Finset.mem_union] at l
    exact l.elim (u _) (t _)
  · rw [BoolFormula.size];omega
  rw [BoolFormula.eval,Bool.and_eq_true,z _ _ _ _ e]
  exact and_congr_right (r _ _ _ _ e)

theorem boxes (p : u≤w) (g : ∀ b : Fin 2 → Bool,
    Under D w j (fun t m a v => R t m a v ∧ modes u a=b) S) :
    Under D w (sum (limit w) (sum (limit w) j)) R S := by
  apply branch (position D p 0)
  intro x
  apply branch (position D p 1)
  intro y
  let b : Fin 2 → Bool := fun i => if i=0 then x else y
  obtain ⟨F,h,c,z⟩ := g b
  refine ⟨F,h,c,?_⟩
  rintro t m a v fit ⟨⟨e,f⟩,r⟩
  have u₀ : modes u a 0=x := f
  have u₁ : modes u a 1=y := r
  exact z _ _ _ _ fit ⟨e,by funext i;fin_cases i;exact u₀;exact u₁⟩

end
end KnotRoundTrip.Next.Shore.Slim
