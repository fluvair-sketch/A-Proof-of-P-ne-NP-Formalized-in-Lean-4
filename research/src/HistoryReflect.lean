import CutSkeleton

set_option maxHeartbeats 60000
set_option maxRecDepth 400

/-!
At every physical instant the binary prefix excludes exactly the
same rivals as the original control trace. No programs have to know
the set of remaining rivals, and it is never given to the machine.
-/
namespace Elevator.Volume
open KnotRoundTrip.Next Horizontal
open scoped Classical
noncomputable section
variable {A : Type} {m : ℕ} (f : A → Trace m)

theorem partial_reflect (sep : Inside.Coding.independent f)
    (u v : A) (p q r t : Trace m) (left : p++(q++r)=f u) (right : p++t=f v)
    (sub : prune f p q <+: prune f p t) : q <+: t := by
  induction q generalizing p t with
  | nil => exact List.nil_prefix
  | cons a q ih =>
    cases t with
    | nil =>
      rw [List.append_nil] at right
      have eq : v=u := sep v u ⟨(a::q)++r,by rw [←right,left]⟩
      subst v
      have bad : (a::q)++r = ([] : Trace m) := List.append_cancel_left
        (left.trans (right.symm.trans (List.append_nil p).symm))
      exact (List.cons_ne_nil a (q++r) bad).elim
    | cons b t =>
      have lu : p++[a]++(q++r)=f u := by rw [List.append_assoc];exact left
      have rv : p++[b]++t=f v := by rw [List.append_assoc];exact right
      rw [prune,prune] at sub
      by_cases eq : a=b
      · subst b
        apply List.cons_prefix_cons.mpr
        refine ⟨rfl,ih (p++[a]) t lu rv ?_⟩
        by_cases split : forkAt f p
        · rw [ite_eq_left split,ite_eq_left split,List.cons_prefix_cons] at sub
          exact sub.2
        · rw [ite_eq_right split,ite_eq_right split] at sub
          exact sub
      · have split : forkAt f p := ⟨u,v,a,b,eq,⟨_,lu⟩,⟨_,rv⟩⟩
        rw [ite_eq_left split,ite_eq_left split,List.cons_prefix_cons] at sub
        exact (eq sub.1).elim

theorem partial_map {v : A} {q : Trace m} (sub : q <+: f v) :
    prune f [] q <+: reduced f v := by
  obtain ⟨r,h⟩ := sub
  rw [reduced,←h,Horizontal.app]
  exact List.prefix_append _ _

end
end Elevator.Volume
#print axioms Elevator.Volume.partial_reflect
