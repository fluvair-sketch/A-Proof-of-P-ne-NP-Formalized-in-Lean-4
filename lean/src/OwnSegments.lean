import OwnMotionLift
import OwnMacroPath
import OwnScans

/-! Concatenate physically timed segments, dropping only a step
that really occurred in a fused handoff. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {M : TM 1} {a b c d : Cfg 1 M.Q} {p n m t r R B : ℕ} {F : Model M}

theorem after (h : M.reachesIn p a b) (i : ℕ) : frame M a (p+i)=frame M b i := by
  rw [frame,Nat.add_comm,Function.iterate_add_apply,Elevator.Third.sim _ h];rfl

theorem spent (h : M.reachesIn p a b) (F : Model M) (i : ℕ) :
    changes F a (p+i)=changes F a p+changes F b i := by
  rw [split,show frame M a p=b from Elevator.Third.sim _ h]

theorem truncate (h : M.reachesIn p a b) (am : radius M a (p+n) R) : radius M b n R := by
  intro i l
  rw [←after h]
  exact am _ (Nat.add_le_add_left l _)

theorem glue_radius (h : M.reachesIn n b c) (first : radius M b n R)
    (rest : radius M c m R) : radius M b (n+m) R := by
  intro s l
  by_cases k : s≤n
  · exact first _ k
  have e : s=n+(s-n) := by omega
  rw [e,after h]
  exact rest _ (by omega)

theorem enlarge (h : radius M b n r) (l : r≤R) : radius M b n R := by
  intro i u
  obtain ⟨p,q,v⟩ := h i u
  exact ⟨p.trans l,q.trans l,v.trans l⟩

theorem bound (path : M.reachesIn t c d) (base : metaAtMost r (viewMeta c)) :
    radius M c t (r+t) := by
  intro i u
  obtain ⟨p,q,v⟩ := natural path base u
  exact ⟨p.trans (by omega),q.trans (by omega),v.trans (by omega)⟩

theorem last (path : M.reachesIn t c d) (h : radius M c t r) :
    metaAtMost r (viewMeta d) := by
  have a := h t le_rfl
  rw [show frame M c t=d from Elevator.Third.sim _ path] at a
  exact a

theorem joined (prior : M.reachesIn p a b) (core : M.reachesIn n b c)
    (post : M.reachesIn t c d) (start : metaAtMost B (viewMeta a))
    (room : radius M b n r) (F : Model M) :
    M.reachesIn (p+(n+t)) a d ∧
      changes F a (p+(n+t))≤p+changes F b n+t ∧
      radius M a (p+(n+t)) (B+p+r+t) := by
  refine ⟨M.reachesIn_trans prior (M.reachesIn_trans core post),?_,?_⟩
  · rw [spent prior,spent core]
    have := trivial_bound F a p
    have := trivial_bound F c t
    omega
  exact glue_radius prior (enlarge (bound prior start) (by omega))
    (glue_radius core (enlarge room (by omega))
      (enlarge (bound post (last core room)) (by omega)))

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.joined
#print axioms CoastlineQ.Own.Motion.truncate
