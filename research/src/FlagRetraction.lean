import FlagSlide

/-! Two further homotopies, followed by the complete simultaneous
strong deformation. B has no restriction on the switch. A is
contracted only on the entire switch-zero part. -/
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

theorem descend (a : Region G d w) (t : I) :
    permitted a ((get a).1,drain G t (get a).2 0) := by
  have h := readable a
  have l : (get a).2 0=0 → drain G t (get a).2 0 0=0 :=
    fun e => zeroed e le_rfl G t
  refine ⟨⟨h.1.1,down h.1.2 t⟩,fun p => l (h.2.1 p),h.2.2.1.imp_left l,fun f => ?_⟩
  rw [h.2.2.2 f]
  exact Prod.ext rfl (funext fun i => fixed_at (u:=0) (v:=0) (i:=i) rfl G t)

theorem drain_path (G : Graph) (d : Bool) (w : W) :
    (packAt G d w).HomotopicWith (flat G d w) stays := by
  have c : Continuous (fun s : I×Region G d w => get s.2) := get_c.comp continuous_snd
  refine stage (fun s => put s.2 ((get s.2).1,drain G s.1 (get s.2).2 0))
    (put_c continuous_snd ((continuous_fst.comp c).prodMk
      (drain_c G continuous_fst (continuous_snd.comp c) continuous_const)))
    ?_ ?_ (fun t a => placed (descend a t))
  · intro a;rw [first];rfl
  intro a;rw [done (readable a).1.2.1];rfl

theorem bending (a : Region G d w) (t : I) : permitted a (bend t (get a).1,0) := by
  refine ⟨neutral (cone (readable a).1.1 t),fun _ => rfl,.inl rfl,fun f => ?_⟩
  rw [restored f];exact Prod.ext (still t) rfl

theorem bend_path (G : Graph) (d : Bool) (w : W) :
    (flat G d w).HomotopicWith (target G d w) stays := by
  have c : Continuous (fun s : I×Region G d w => (get s.2).1) :=
    continuous_fst.comp (get_c.comp continuous_snd)
  refine stage (fun s => put s.2 (bend s.1 (get s.2).1,0))
    (put_c continuous_snd ((bend_c continuous_fst c).prodMk continuous_const))
    ?_ ?_ (fun t a => placed (bending a t))
  · intro a;rw [bend_start];rfl
  intro a;rw [bend_end];rfl

theorem all_at_once (G : Graph) (d : Bool) (w : W) :
    (copy G d w).HomotopicWith (target G d w) stays :=
  (((clear_path G d w).trans (align_path G d w)).trans (drain_path G d w)).trans (bend_path G d w)

theorem deformation (G : Graph) (d : Bool) (w : W) :
    ∃ H : I×Region G d w → Space, Continuous H ∧
      (∀ a, H (0,a)=a.val) ∧ (∀ a, H (1,a)=anchor a) ∧
      (∀ t a, preserved a (H (t,a))) := by
  obtain ⟨H⟩ := all_at_once G d w
  exact ⟨H,H.continuous,H.map_zero_left,H.map_one_left,H.prop'⟩

end
end KnotRoundTrip.Next.Flags
