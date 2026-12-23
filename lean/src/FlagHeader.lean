import FlagAll

/-! The existing printed formula is literally the beginning of both
new formulas. No coordinate is added to the visible window. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

theorem original (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (Spot.Ordered.print d z)=true ↔
    (a 1=true ∧ a 0=(if d then true else a 2)) ∧
    (CNF.evalTotal (skip 2 a) (NameSwap.pivot (data z))=true ∧
     CNF.evalTotal (skip (cut z) a) (Elevator.Middle.expand z)=true) ∧
    (a 2=true → project z a=Chambers.zero) := by
  simp only [Spot.Ordered.eval,rest,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,Spot.test]

def pins (d : Bool) (p : Space) :=
  p 1=1 ∧ p 0=(if d then 1 else p 2) ∧ (d=false → p 2=0 ∨ p 2=1)
def closed (z : W) (p : Space) := p 2=0 ∨ proj z p=0

theorem chosen (v : oldOK d z p) :
    pins d p ∧ closed z p := by
  have h (m : ℕ → Prop) := (original _ _ _).mp (v _ (corner_of p m))
  have m : p 1=1 := by simpa [co] using (h (fun _ => False)).1.1
  have l := (h (fun k => k=2)).1.2
  have r := (h (fun k => k=0)).1.2
  have f := (h (fun _ => False)).1.2
  have c : closed z p := by
    by_cases e : p 2=0
    · exact .inl e
    right
    have g := (h (fun _ => True)).2.2 (by simp [co,e])
    funext i
    by_cases t : i<Spot.n z
    · have a := congrFun g i
      rw [Spot.visible _ _ _ t] at a
      rw [proj,ite_eq_left t]
      simpa [co,Chambers.zero] using a
    exact ite_eq_right t
  refine ⟨⟨m,?_⟩,c⟩
  cases d
  · change p 0=p 2 ∧ _
    by_cases u : p 2=0
    · simp [co,u] at r
      exact ⟨r.trans u.symm,fun _ => .inl u⟩
    have q : p 0=1 := by simpa [co,u] using l
    have w : p 2=1 := by simpa [co,q] using f.symm
    exact ⟨q.trans w.symm,fun _ => .inr w⟩
  exact ⟨by simpa [co] using f,fun t => (Bool.false_ne_true t.symm).elim⟩

theorem upper {w : W} (v : oldOK d (board w) p) (t : p 2≠0) : p 3=0 := by
  let a := co p (fun _ => True)
  have h := ((original _ _ _).mp (v a (corner_of p _))).2.1.1
  rw [Spot.Free.public_data] at h
  have j : skip 2 a 0=true := by
    change a 2=true
    simp [a,co,t]
  have s := Spot.Free.forced w j h
  change a 3=false at s
  simpa [a,co] using s

theorem projection (h : p∈cube (formula G d z)) : proj z p∈cube (Elevator.Middle.expand z) := by
  refine ⟨fun i => ?_,fun b q => ?_⟩
  · rw [proj];split
    · exact h.1 _
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨a,t,rfl⟩ := Spot.base_point p z b q
  exact Chambers.full ((original _ _ _).mp ((logic _ _ _ _).mp (h.2 _ t).2).1).2.1.2

theorem follows (w : W) (v : pins d p) (c : closed (board w) p)
    (b : proj (board w) p∈cube (Elevator.Middle.expand (board w))) (q : p 3=0) :
    oldOK d (board w) p := by
  let z := board w
  intro a t
  refine (original _ _ _).mpr ⟨⟨(t 1).2 v.1,?_⟩,⟨?_,?_⟩,?_⟩
  · cases d
    · rcases v.2.2 rfl with u|u
      · exact ((t 0).1 (v.2.1.trans u)).trans ((t 2).1 u).symm
      exact ((t 0).2 (v.2.1.trans u)).trans ((t 2).2 u).symm
    exact (t 0).2 v.2.1
  · rw [Spot.Free.public_data]
    exact Spot.Free.good w ((t 3).1 q)
  · have e : corner (proj z p) (project z a) := by
      intro i
      by_cases l : i<Spot.n z
      · rw [proj,ite_eq_left l,Spot.visible _ _ _ l];exact t _
      simp [proj,project,Chambers.trim,l]
    have o := (b.2 _ e).2
    refine Eq.trans ?_ o
    apply CNF.evalTotal_eq_of_agree_internal
    intro L h u m
    have j := ((Clause.var_le_maxVar m).trans (CNF.clause_maxVar_le_maxVar h)).trans
      (CNF.maxVar_le_encode_length _)
    exact (Spot.visible _ _ _ (Nat.lt_succ_of_le j)).symm
  intro u
  have f : proj z p=0 := c.resolve_left (fun h => Bool.false_ne_true (((t 2).1 h).symm.trans u))
  funext i
  by_cases l : i<Spot.n z
  · have y := congrFun f i
    rw [proj,ite_eq_left l] at y
    exact (Spot.visible _ _ _ l).trans ((t _).1 y)
  exact ite_eq_right l

end
end KnotRoundTrip.Next.Flags
