import FlagLift
import FlagDrain
import Mathlib.Topology.Homotopy.Contractible

/-! The concrete auxiliary wires realize the original flag complex
up to genuine homotopy equivalence in Mathlib. The proof constructs
both maps and both homotopies, not just correspondences of vertices. -/
namespace KnotRoundTrip.Next.Flags
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {u v x y : Space} {i j k : ℕ}

open scoped ContinuousMap

theorem sweep {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y] {S : Set Y}
    {f g : C(T,↥S)} (H : I×T → Y) (c : Continuous H)
    (p : ∀ a, H a∈S) (a : ∀ t, H (0,t)=(f t).val) (b : ∀ t, H (1,t)=(g t).val) :
    f.Homotopic g :=
  ⟨⟨⟨fun x => ⟨H x,p x⟩,c.subtype_mk _⟩,fun x => Subtype.ext (a x),fun x => Subtype.ext (b x)⟩⟩

def forget (G : Graph) : C(↥(high G),↥(crown G)) :=
  ⟨fun p => ⟨p.val.1,footprint p.property⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
def place (G : Graph) : C(↥(crown G),↥(high G)) :=
  ⟨fun p => ⟨(expand p.val,fill G p.val),section_ok p.property⟩,
    ((expand_c.prodMk (fill_c G)).comp continuous_subtype_val).subtype_mk _⟩
def large (G : Graph) : C(↥(high G),↥(high G)) :=
  ⟨fun p => ⟨(expand p.val.1,p.val.2),by rw [←finish_at];exact stages p.property _⟩,
    (((expand_c.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _⟩

theorem on_graph (G : Graph) :
    ((forget G).comp (place G)).Homotopic (ContinuousMap.id _) := by
  symm
  exact sweep (fun p => stretch p.2.val p.1)
    (stretch_c continuous_fst (continuous_subtype_val.comp continuous_snd))
    (fun p => safe p.2.property p.1) (fun p => begin_at _) (fun p => finish_at _)

theorem on_space (G : Graph) :
    (ContinuousMap.id _).Homotopic (large G) := by
  let q := fun p : I×↥(high G) => p.2.val
  have c : Continuous q := continuous_subtype_val.comp continuous_snd
  exact sweep (fun p => (stretch (q p).1 p.1,(q p).2))
    ((stretch_c continuous_fst (continuous_fst.comp c)).prodMk (continuous_snd.comp c))
    (fun p => stages p.2.property p.1)
    (fun p => Prod.ext (begin_at _) rfl) (fun p => Prod.ext (finish_at _) rfl)

variable {T : Type*} [TopologicalSpace T]
def meet (f g : C(T,↥(high G))) (h : ∀ t, (f t).val.1=(g t).val.1) : C(T,↥(high G)) :=
  ⟨fun t => ⟨((f t).val.1,drain G 1 (f t).val.2 (g t).val.2),
    high_move (f t).2 (by rw [h];exact (g t).2) _⟩,
   (continuous_fst.comp (continuous_subtype_val.comp f.continuous) |>.prodMk
     (drain_c G continuous_const (continuous_snd.comp (continuous_subtype_val.comp f.continuous))
       (continuous_snd.comp (continuous_subtype_val.comp g.continuous)))).subtype_mk _⟩

theorem toward (f g : C(T,↥(high G))) (h : ∀ t, (f t).val.1=(g t).val.1) :
    f.Homotopic (meet f g h) := by
  have c : Continuous (fun t : I×T => (f t.2).val) :=
    continuous_subtype_val.comp (f.continuous.comp continuous_snd)
  have k : Continuous (fun t : I×T => (g t.2).val) :=
    continuous_subtype_val.comp (g.continuous.comp continuous_snd)
  exact sweep (fun t => ((f t.2).val.1,drain G t.1 (f t.2).val.2 (g t.2).val.2))
    ((continuous_fst.comp c).prodMk (drain_c G continuous_fst
      (continuous_snd.comp c) (continuous_snd.comp k)))
    (fun t => high_move (f t.2).2 (by rw [h];exact (g t.2).2) t.1)
    (fun t => Prod.ext rfl (first _ _ _)) (fun _ => rfl)

theorem along (f g : C(T,↥(high G))) (h : ∀ t, (f t).val.1=(g t).val.1) :
    f.Homotopic g := by
  have p : meet f g h=meet g f (fun t => (h t).symm) := by
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    refine Prod.ext (h t) ?_
    change drain G 1 (f t).val.2 (g t).val.2=drain G 1 (g t).val.2 (f t).val.2
    have a := (f t).property.1.2.1
    have b := (g t).property.1.2.1
    rw [last a b,last b a]
    exact funext fun _ => min_comm _ _
  exact (toward f g h).trans (by rw [p];exact (toward g f _).symm)

def splitter (G : Graph) : ↥(high G) ≃ₕ ↥(crown G) where
  toFun := forget G
  invFun := place G
  left_inv := (along ((place G).comp (forget G)) (large G) (fun _ => rfl)).trans (on_space G).symm
  right_inv := on_graph G

end
end KnotRoundTrip.Next.Flags
