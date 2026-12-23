import SingleApex

/-! The declared switch is part of the new NP board. The public
question and every other formula bit are held fixed. Its slices
are compared at the level of actual existential observations. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

def observes (z : Bits) (b s t h x y l : Bool) :=
  ∃ u, CNF.evalTotal u (formula z)=true ∧ u (Overall.N z)=b ∧ marks (data z u) s t h x y l
def normalize (a : TotalAssignment) := Function.update a 2 (a 7 && a 8)

theorem factor : observes z b s t h x y l ↔ Gate.observes false b z s t h x y l := by
  constructor
  · rintro ⟨v,k,o,m⟩
    obtain ⟨g,w⟩ := (reads z v).mp k
    rw [o] at w
    obtain ⟨⟨a,d,e,f,h₁⟩,l₁⟩ := w
    have t₀ : Gate.enabled false b (normalize (data z v)) := by
      refine ⟨a,d,e,?_,?_⟩
      · intro n u
        rw [normalize,Function.update_self]
        exact (Bool.and_eq_true _ _).mpr ⟨Bool.eq_true_of_not_eq_false n,u⟩
      intro u r
      rw [normalize,Function.update_self,Bool.and_eq_true] at r
      exact h₁ (by change data z v 7≠b at u;rw [r.1] at u;cases b <;> first | rfl | contradiction)
        (f r.1 r.2)
    have m₀ : marks (normalize (data z v)) s t h x y l := m
    have w₀ : Gate.safe false b z (normalize (data z v)) := by
      refine ⟨t₀,?_⟩
      have eq : skip 3 (normalize (data z v))=skip 3 (data z v) := by
        funext i;simp [skip,normalize,show i+3≠2 by omega]
      rw [eq];exact l₁
    exact Gate.factor.mpr ⟨Overall.possible g,Gate.need w₀ m₀⟩
  intro r
  obtain ⟨ok,e⟩ := Gate.factor.mp r
  obtain ⟨a,⟨⟨u,v,w,d,f⟩,k⟩,m⟩ := Gate.choose e
  have w₀ : safe z b (normalize a) := by
    refine ⟨⟨u,v,w,?_,?_⟩,?_⟩
    · intro v k
      rw [normalize,Function.update_self]
      exact (Bool.and_eq_true _ _).mpr ⟨v,k⟩
    · intro i j
      rw [normalize,Function.update_self,Bool.and_eq_true] at j
      have l : a 7≠false := fun t => Bool.false_ne_true (t.symm.trans j.1)
      exact f (by rw [i];exact l) (d l j.2)
    have eq : skip 3 (normalize a)=skip 3 a := by
      funext i;simp [skip,normalize,show i+3≠2 by omega]
    rw [eq];exact k
  refine ⟨_,combine (Overall.highest ok) w₀,flag _ _ _ _,?_⟩
  rw [later]
  exact m

def rays (z : Bits) (b s : Bool) : Set Point := {u | positive u ∧ mass u=1 ∧
  observes z b s (decide (u.1≠0)) (decide (u.2.1≠0)) (decide (u.2.2.1≠0))
    (decide (u.2.2.2.1≠0)) (decide (u.2.2.2.2≠0))}
def allSlots (z : Bits) (b s : Bool) : Set Point := {u | positive u ∧ unit u ∧
  observes z b s (decide (u.1≠0)) (decide (u.2.1≠0)) (decide (u.2.2.1≠0))
    (decide (u.2.2.2.1≠0)) (decide (u.2.2.2.2≠0))}
theorem ray (z : Bits) (b s : Bool) : rays z b s=Gate.sectionAt false b z s := by
  ext u;exact and_congr_right fun _ => and_congr_right fun _ => factor
theorem total (z : Bits) (b s : Bool) : allSlots z b s=Gate.projected false b z s := by
  ext u;exact and_congr_right fun _ => and_congr_right fun _ => factor

theorem fills (g : Overall.clean z) :
    ContractibleSpace ↥(rays z b s) ↔ b=true ∨ s=false ∨ Tandem.test z := by
  rw [ray,←show Gate.canFill false b z s ↔ ContractibleSpace ↥(Gate.sectionAt false b z s)
    from Iff.rfl,Gate.point g]
  cases s <;> cases b <;> simp

theorem precise (g : Overall.clean z) :
    observes z true s t h x y l ∧ ¬observes z false s t h x y l ↔
    s=true ∧ t=true ∧ h=true ∧ x=false ∧ y=false ∧ l=true ∧ ¬Tandem.test z := by
  rw [factor,factor,Gate.delta g]

end
end KnotRoundTrip.Next.Shore.Apex.Single
