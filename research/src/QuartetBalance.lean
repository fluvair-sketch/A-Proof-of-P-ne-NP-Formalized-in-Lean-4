import QuartetPressure

/-! No balance axiom or common original history is imposed. The two conditioned inequalities and marginal identities force all three control-pair histograms to be uniform in every optimal local system. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {x₀ x₁ x₂ : Obs}
theorem tight (h : ∀ a b c, joint x₀ x₁ a b≤joint x₀ x₂ a c) :
    ∀ a b c, joint x₀ x₁ a b=joint x₀ x₂ a c := by
  intro a b c
  have p := h a false false
  have q := h a true false
  have s := h a false true
  have t := h a true true
  have l := split_second x₀ x₁ a
  have u := split_second x₀ x₂ a
  cases b <;> cases c <;> omega

theorem fair (h : ∀ a b c, joint x₀ x₁ a b≤joint x₀ x₂ a c)
    (v : ∀ a b c, joint x₀ x₁ a b≤joint x₁ x₂ b c) :
    ∀ a b, joint x₀ x₁ a b=1 ∧ joint x₀ x₂ a b=1 ∧ joint x₁ x₂ a b=1 := by
  have p := tight h
  have q : ∀ a b c, joint x₀ x₁ a b=joint x₁ x₂ b c := by
    intro a b c
    rw [commute]
    exact tight (x₁:=x₀) (fun b a c => by rw [commute];exact v a b c) b a c
  have r (a b) : joint x₀ x₁ a b=joint x₀ x₁ false false := calc
    _ = joint x₀ x₂ a false := p .. 
    _ = joint x₀ x₁ a false := (p ..).symm
    _ = joint x₁ x₂ false false := q ..
    _ = _ := (q ..).symm
  have m := split_second x₀ x₁ false
  have n := split_second x₀ x₁ true
  rw [r false true] at m
  rw [r true false,r true true] at n
  have y := total x₀
  have t : joint x₀ x₁ false false=1 := by omega
  intro a b
  exact ⟨(r a b).trans t,(p a false b).symm.trans ((r ..).trans t),
    (q false a b).symm.trans ((r ..).trans t)⟩

def uniformPairs (F : Family) :=
  ∀ a b, centreCount F a b=1 ∧ columnCount F 0 a b=1 ∧ columnCount F 1 a b=1

theorem balanced (g : j<Tandem.span z) (h : Local z F) (l : low F j) :
    uniformPairs F := by
  apply fair (x₀:=pick F hub 0) (x₁:=pick F hub 1) (x₂:=pick F hub 2)
  · intro a b c
    have u := sandwich g h l (a,b,!c) (by decide : 0<2)
    have v := u.1.trans u.2
    simp only [Bool.not_not] at v
    exact v
  intro a b c
  have u := sandwich g h l (a,b,!c) (by decide : 1<2)
  have v := u.1.trans u.2
  simp only [Bool.not_not] at v
  exact v

theorem forced_counts (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (p : Key) :
    histogram F (left j p) 0 1 p.1 p.2.1=1 ∧
    histogram F (left j p) 0 (gateH j p) p.1 true=1 ∧
    histogram F (right j p) 0 (gateH j p) p.1 true=1 ∧
    histogram F (right j p) 0 2 p.1 (!p.2.2)=1 := by
  obtain ⟨a,b,c⟩ := relabel g h p (by decide : 0<2)
  have r := balanced g h l
  have x := (r p.1 p.2.1).1
  have y := (r p.1 (!p.2.2)).2.1
  have e := sandwich g h l p (by decide : 0<2)
  have k : wireCount F j p 0=1 := le_antisymm (e.2.trans_eq y) (x.symm.trans_le e.1)
  change _ ∧ _ ∧ histogram F (rightAt 0 j p) _ _ _ _=1 ∧
    histogram F (rightAt 0 j p) _ _ _ _=1
  rw [a,b,c]
  exact ⟨x,k,k,y⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet
