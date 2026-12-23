import FlagRegion

/-! The first two homotopies clean the guard and discard only the
redundant coordinates. They work continuously above the whole base. -/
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

open scoped ContinuousMap
open Chambers.Geo (line)

theorem clear_path (G : Graph) (d : Bool) (w : W) :
    (copy G d w).HomotopicWith (cut3 G d w) stays := by
  have c : Continuous (fun s : I×Region G d w => s.2.val) :=
    continuous_subtype_val.comp continuous_snd
  refine stage (fun s => line s.2.val (clear s.2.val) s.1)
    (line_c c (c_clear.comp c) continuous_fst)
    (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _) ?_
  intro t a
  have h := transition (real a) t
  refine ⟨⟨h.1.1,fun v => h.2.trans (a.2.2 v)⟩,h.1.2,fun f => ?_⟩
  have e : clear a.val=a.val :=
    fixed_clear ((congrFun f 3).trans (fixed_insert w G d (shown a) (base,0)))
  exact funext fun i => (Chambers.Geo.along a.2.1.1 (clean (real a)).1.1 t).2 i
    (congrFun e.symm _)

theorem align_path (G : Graph) (d : Bool) (w : W) :
    (cut3 G d w).HomotopicWith (packAt G d w) stays := by
  have g : Continuous (fun s : I×Region G d w => cut3 G d w s.2) :=
    (cut3 _ _ _).continuous.comp continuous_snd
  have h : Continuous (fun s : I×Region G d w => packAt G d w s.2) :=
    (packAt _ _ _).continuous.comp continuous_snd
  refine stage (fun s => line (clear s.2.val) (put s.2 (get s.2)) s.1)
    (line_c g h continuous_fst) (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _) ?_
  intro t a
  have u := clean (real a)
  have b := placed (readable a)
  have v : put a (get a)∈fiber G d (board w) (shown a) := ⟨b.1.1,b.2.1⟩
  have e : read G (board w) (clear a.val)=read G (board w) (put a (get a)) :=
    (fields_same _ _ _).trans (scanned (readable a).1 _ _ _).symm
  obtain ⟨k,m⟩ := Chambers.Geo.along u.1.1 v.1.1 t
  have y := common u v e ((m 3 ((cleared _).trans
    (fixed_insert _ _ _ _ _).symm)).trans (cleared _)) m k
  refine ⟨⟨y.1.1,fun f => y.2.trans ((off _ (by decide : 2≠3)).trans (a.2.2 f))⟩,
    y.1.2,fun f => ?_⟩
  have q : clear a.val=a.val :=
    fixed_clear ((congrFun f 3).trans (fixed_insert w G d (shown a) (base,0)))
  exact funext fun i => (m i (congrFun (q.trans (b.2.2 f).symm) _)).trans (congrFun q _)

end
end KnotRoundTrip.Next.Flags
