import TripletLabel
import CubeGeometry

/-! A repeated coordinate is genuinely present in the finite
witness width. Changing just one occurrence would break the
equation, which cannot happen outside that width. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

open Chambers (vertex)
open Chambers.Geo (cube)
variable {φ : CNF}
theorem physical (h : CNF.evalTotal u φ=true) (ne : i≠j)
    (p : ∀ a, CNF.evalTotal a φ=true → a i=a j) : i<Chambers.width φ := by
  by_contra e
  let v := Function.update u i (!u i)
  have x : CNF.evalTotal v φ=true := by
    refine Eq.trans ?_ h
    apply CNF.evalTotal_eq_of_agree_internal
    intro c t l k
    have w := (Clause.var_le_maxVar k).trans
      ((CNF.clause_maxVar_le_maxVar t).trans (CNF.maxVar_le_encode_length _))
    exact Function.update_of_ne (ne_of_lt ((Nat.lt_succ_of_le w).trans_le (le_of_not_gt e))) _ _
  have b := p v x
  rw [show v i=(!u i) from Function.update_self _ _ _,
    show v j=u j from Function.update_of_ne ne.symm _ _,←p u h] at b
  exact (by decide : ∀ x : Bool, (!x)≠x) (u i) b

theorem present (h : CNF.evalTotal u (joint z)=true)
    (j : Fin (Tandem.span z)) (i : Fin 3) :
    addr z (varAt z j i)<Chambers.width (joint z) :=
  physical h (distinct z false j i 0).symm
    (fun v p => (show v (field z false j.val i 0)=v (addr z (varAt z j i)) from
      tied p false j i 0).symm)

theorem vertex_for (h : Overall.clean z) (r : Target z) :
    ∃ u, vertex (joint z) u ∧ label z u=r.val := by
  obtain ⟨u,g,t⟩ := realizes h r
  refine ⟨_,Chambers.full g,?_⟩
  rw [←t]
  funext j i
  exact ite_eq_left (present g j i)

theorem labels (z : Bits) :
    (∃ u, vertex (joint z) u) ↔ Overall.clean z ∧ Nonempty (Target z) := by
  constructor
  · rintro ⟨u,k⟩
    exact ⟨Overall.possible ((together _ _).mp k.2).1,⟨⟨_,active k.2⟩⟩⟩
  rintro ⟨h,⟨r⟩⟩
  obtain ⟨u,g,_⟩ := vertex_for h r
  exact ⟨u,g⟩

end
end KnotRoundTrip.Next.Shore.Triplet
