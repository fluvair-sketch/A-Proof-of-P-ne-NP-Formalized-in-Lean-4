import OffsetPrism

/-! Exact cost of the shear at every real solution, with an
independent budget on each coordinate. This statement is about
the location in the actual solution space, not a run time. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Spot (flat fiber form plain proj toggle idx)
open Chambers.Geo (draw)
open BarrierRoundTrip.Stars (W)
variable {u : W} {d : Bool} {a : TotalAssignment} {t : ℝ}

def openBoth (d : Bool) (r : Space) := 1/2≤r 2 ∧ 1/2≤r (idx d)
def cut (p : Space) := min (p 2) (1-p 2)

theorem first_two (h : p∈flat u y) (d : Bool) :
    shear d 1 p 2=p 2 ∧ shear d 1 p (idx d)=p 2 := by
  rw [switchAt,copy,zero_at h.1];simp

theorem restricted (h : p∈flat u y) (q0 : q∈fiber d u y)
    (b : near r (shear d 1 p) q) : cut p≤r 2 ∧ cut p≤r (idx d) := by
  have l := b 2
  have s := b (idx d)
  have f := first_two h d
  rw [f.1] at l
  rw [f.2,agrees q0.1] at s
  have v : cut p≤|p 2-q 2| := by
    rcases Spot.discrete q0.1 with e|e
    · rw [e,sub_zero];exact (min_le_left _ _).trans (le_abs_self _)
    rw [e]
    have k := neg_le_abs (p 2-1)
    exact (min_le_right _ _).trans (by linarith)
  exact ⟨v.trans l,v.trans s⟩

theorem affordable (h : p∈flat u y) (n : ∀ i, 0≤r i) (q0 : q∈fiber d u y)
    (k : ∀ i, i≠idx d → i≠2 → q i=p i) (b : |p 2-q 2|=cut p)
    (e : cut p≤r 2 ∧ cut p≤r (idx d)) : near r (shear d 1 p) q := by
  intro i
  by_cases a : i=2
  · subst i;rw [switchAt,b];exact e.1
  by_cases t : i=idx d
  · subst i;rw [(first_two h d).2,agrees q0.1,b];exact e.2
  rw [shear,ite_eq_right t,k _ t a,sub_self,abs_zero]
  exact n _

theorem measured_point (h : p∈flat u y) (d : Bool) (n : ∀ i, 0≤r i) :
    shear d 1 p∈tube (fiber d u y) r ↔ cut p≤min (r 2) (r (idx d)) := by
  constructor
  · rintro ⟨_,q,t,k⟩
    exact le_min_iff.mpr (restricted h t k)
  intro f
  have b := le_min_iff.mp f
  have a := h.1.1 2
  obtain ⟨⟨q,t,l,g⟩,u0⟩ := prism h d
  refine ⟨gentle ⟨zero_le_one,le_rfl⟩ h.1 d,?_⟩
  by_cases v : p 2≤1-p 2
  · exact ⟨q,t,affordable h n t g (by rw [l,sub_zero,abs_of_nonneg a.1,cut,min_eq_left v]) b⟩
  obtain ⟨z,s,e,k⟩ := u0 (by linarith)
  refine ⟨z,s,affordable h n s k ?_ b⟩
  rw [e,abs_of_nonpos (sub_nonpos.mpr a.2),cut,min_eq_right (le_of_not_ge v)]
  ring

theorem close_all (n : ∀ i, 0≤r i) (e : openBoth d r ∨ ¬(y=0 ∧ Spot.on u)) :
    Set.MapsTo (shear d 1) (flat u y) (tube (fiber d u y) r) := by
  intro p h
  apply (measured_point h d n).mpr
  rcases e with m|m
  · have a : cut p≤1/2 := by rw [cut,min_le_iff];by_cases q : p 2≤1/2; exact .inl q; right;linarith
    exact a.trans (le_min m.1 m.2)
  have v := not_not.mp (mt (levels h d).2 m)
  exact (min_le_left _ _).trans (v.symm ▸ le_min (n _) (n _))

theorem current (u : W) (y : Space) (d : Bool) (h : ∀ i, 0≤r i) (v : p∈fiber d u y) :
    p∈tube (fiber d u y) r :=
  ⟨v.1.1,p,v,fun i => by simpa using h i⟩

theorem joins (h : y∈cube (Elevator.Middle.expand u)) (n : ∀ i, 0≤r i)
    (e : openBoth d r ∨ ¬(y=0 ∧ Spot.on u)) : IsPathConnected (tube (fiber d u y) r) := by
  have a := Spot.home d h
  have m := close_all n e
  have f (p : Space) (v : p∈fiber d u y) : p∈shear d 1 '' flat u y :=
    ⟨_,lower v,by rw [compose_shear,add_neg_cancel,neutral];rfl⟩
  have j := (Spot.trivial h).image' (fixed_c d 1).continuousOn
  refine ⟨_,current _ _ _ n a,fun p t => ?_⟩
  obtain ⟨v,q,s,k⟩ := t
  refine ((j.joinedIn _ (f _ a) _ (f _ s)).mono m.image_subset).trans ?_
  refine ⟨line q p,fun t => ⟨(along s.1.1 v t).1,q,s,?_⟩⟩
  have u := combine (p:=q) (q:=q) (r:=r) (fun i => by simpa using n i) k t
  have z : line q q t=q := funext fun i => Flags.blend_fixed _ _
  rwa [z] at u
end
end KnotRoundTrip.Next.Offset
