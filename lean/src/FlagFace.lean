import FlagSection

/-! In the cleaned face (coordinate 3 off), the old free coordinates
can all move at once while the new packet and projection stay fixed. -/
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

open Chambers.Geo (between line)
variable {q r : Space}

theorem between_projection (m : between p q r) (l : proj z p=proj z q) :
    proj z r=proj z p := by
  funext i
  have e := congrFun l i
  by_cases a : i<Spot.n z
  · simp only [proj,ite_eq_left a] at e ⊢
    exact m _ e
  simp only [proj,ite_eq_right a]

theorem between_reads (m : between p q r) (e : read G z p=read G z q) :
    read G z r=read G z p := by
  refine Prod.ext ?_ ?_
  · funext i
    have v : values G z p i=values G z q i := congrFun (congrArg Prod.fst e) i
    change values G z r i=values G z p i
    by_cases h : i<G.size
    · simp only [values,ite_eq_left h] at v ⊢
      split_ifs at v ⊢ <;> first | exact m _ v | rw [m _ (by linarith : p (site z i)=q (site z i))]
    simp only [values,ite_eq_right h]
  funext i
  have v : slackAt G z p i=slackAt G z q i := congrFun (congrArg Prod.snd e) i
  change slackAt G z r i=slackAt G z p i
  by_cases h : i<G.size
  · simp only [slackAt,ite_eq_left h] at v ⊢
    exact m _ v
  simp only [slackAt,ite_eq_right h]

theorem common (a : p∈fiber G d (board w) y) (b : q∈fiber G d (board w) y)
    (e : read G (board w) p=read G (board w) q) (l : r 3=0)
    (m : between p q r) (u : Chambers.Geo.unit r) :
    r∈fiber G d (board w) y ∧ r 2=p 2 := by
  let z := board w
  have v := (space _ _ _ _).mp a.1
  have f := (space _ _ _ _).mp b.1
  have h : proj z r=proj z p := between_projection m (a.2.trans b.2.symm)
  have k := between_reads m e
  have s : p 2=q 2 := (zero_wire G z p).symm.trans
    ((congrFun (congrArg Prod.snd e) 0).trans (zero_wire G z q))
  have c := m _ s
  have x := chosen v.2.2.1
  have t := chosen f.2.2.1
  have g : p 0=q 0 := by rw [x.1.2.1,t.1.2.1,s]
  refine ⟨⟨(space _ _ _ _).mpr ⟨u,?_,follows w ?_ ?_ ?_ l,?_,?_⟩,h.trans a.2⟩,c⟩
  · intro i b
    exact (m _ ((v.2.1 i b).trans (f.2.1 i b).symm)).trans (v.2.1 i b)
  · rw [pins,m _ (x.1.1.trans t.1.1.symm),m _ g,c]
    exact x.1
  · rw [closed,h,c];exact x.2
  · rw [h];exact projection a.1
  · exact (m _ (v.2.2.2.1.trans f.2.2.2.1.symm)).trans v.2.2.2.1
  exact k.symm ▸ v.2.2.2.2

theorem fixed_insert (w : W) (G : Graph) (d : Bool) (y : Space) (v : Space×Space) :
    insertAt G d (board w) y v 3=0 := by
  rw [prefix_at _ _ _ _ _ _ (by decide) (before G _).1,Spot.put,
    ite_eq_left (Spot.Ordered.Screen.larger w)]

theorem line_c {T : Type*} [TopologicalSpace T] {x y : T → Space} {t : T → I}
    (a : Continuous x) (b : Continuous y) (c : Continuous t) :
    Continuous (fun s => line (x s) (y s) (t s)) := by
  apply continuous_pi
  intro i
  exact blend_c (continuous_subtype_val.comp c)
    ((continuous_apply i).comp a) ((continuous_apply i).comp b)

end
end KnotRoundTrip.Next.Flags
