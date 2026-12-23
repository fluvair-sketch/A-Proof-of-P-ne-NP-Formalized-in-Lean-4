import SpotBraid

/-! A named unused coordinate lying strictly inside the native
witness width, not a further input. It provides a second free axis
in the recoded chamber. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (vertex width zero)
open NameSwap (pivot)
open scoped Classical
noncomputable section

def spare (z : W) := cut z+n z
def setLast (z : W) (a : TotalAssignment) (c : Bool) :=
  Function.update a (spare z) c

theorem space (z : W) : 2<spare z ∧ spare z<width (plain z) := by
  have a := grow (pivot (data z)) 2
  have b := grow (expand z) (cut z)
  have c : reset.encode.length=60 := rfl
  have e : cut z=(pivot (data z)).encode.length+3 := by
    rw [cut,NameSwap.off,(NameSwap.pivot_spec (data z)).1]
  simp only [spare,n,width,plain,rest,CNF.encode_append,List.length_append,c]
  omega

theorem earlier {z : W} (a : TotalAssignment) (c : Bool) {i : ℕ} (u : i<spare z) :
    setLast z a c i=a i := by rw [setLast,Function.update_of_ne u.ne]

theorem same_end (z : W) (a : TotalAssignment) (c : Bool) :
    project z (setLast z a c)=project z a := by
  funext i
  by_cases h : i<n z
  · rw [visible _ _ _ h,visible z a _ h]
    exact earlier _ _ (by unfold spare;omega)
  simp only [project,Chambers.trim,ite_eq_right h]

theorem unused {z : W} {a : TotalAssignment} (p : vertex (plain z) a) (c : Bool) :
    vertex (plain z) (setLast z a c) := by
  obtain ⟨d,l⟩ := space z
  refine ⟨fun i h => ?_,?_⟩
  · rw [setLast,Function.update_of_ne (ne_of_gt (l.trans_le h)),p.1 _ h]
  have h := p.2
  simp only [plain,rest,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,
    front,test] at h ⊢
  rw [earlier a c (by omega : 0<spare z),earlier a c (by omega : 1<spare z),earlier a c d,
    same_end]
  refine ⟨h.1,⟨?_,?_⟩,h.2.2⟩
  · refine Eq.trans ?_ h.2.1.1
    apply CNF.evalTotal_eq_of_agree_internal
    intro w hw e he
    have b := ((Clause.var_le_maxVar he).trans (CNF.clause_maxVar_le_maxVar hw)).trans
      (CNF.maxVar_le_encode_length _)
    apply earlier
    rw [spare,cut,NameSwap.off,(NameSwap.pivot_spec _).1];omega
  refine Eq.trans ?_ h.2.1.2
  apply CNF.evalTotal_eq_of_agree_internal
  intro w hw e he
  have b := ((Clause.var_le_maxVar he).trans (CNF.clause_maxVar_le_maxVar hw)).trans
    (CNF.maxVar_le_encode_length _)
  exact earlier _ _ (by unfold spare n width;omega : e.var+cut z<spare z)

theorem same_mute (z : W) (a : TotalAssignment) :
    project z (mute a)=project z a := by
  funext i
  by_cases h : i<n z
  · rw [visible _ _ _ h,visible z a _ h,mute,
      Function.update_of_ne (show i+cut z≠2 by have := spacer z;omega)]
  simp only [project,Chambers.trim,ite_eq_right h]

theorem rectangle {z : W} {a b : TotalAssignment} (p : vertex (plain z) a)
    (e : project z a=zero) (t : a 2=true)
    (u : ∀ i, i≠2 → i≠spare z → b i=a i) :
    vertex (plain z) b ∧ project z b=zero := by
  let v := setLast z a (b (spare z))
  have ok : vertex (plain z) v := unused p _
  have same : project z v=zero := (same_end _ _ _).trans e
  have o : ∀ i, i≠2 → b i=v i := by
    intro i h
    by_cases w : i=spare z
    · subst i;simp [v,setLast]
    rw [u i h w]
    exact (Function.update_of_ne w _ _).symm
  cases q : b 2
  · have eq : b=mute v := by
      funext i;by_cases h : i=2
      · subst i;simp [q,mute]
      rw [mute,Function.update_of_ne h,o i h]
    rw [eq];exact ⟨mute_ok ok,(same_mute _ _).trans same⟩
  have eq : b=v := by
    funext i;by_cases h : i=2
    · subst i;exact q.trans ((earlier _ _ (space z).1).trans t).symm
    exact o _ h
  exact eq.symm ▸ (show vertex (plain z) v ∧ project z v=zero from ⟨ok,same⟩)

end
end KnotRoundTrip.Next.Spot
