import FoldWinding

/-! A contraction after the complete first stage, keeping both
travelers and the public projection legal. At the inner parameter
values, a physical spare coordinate separates the points. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}
open Flags (clamp)
open Spot.Ordered.Screen (advance angular xy xy_c slide)
open Square (Pair)

open Spot.Ordered.Screen (blend blend_c blend_ok rise rise_c rise_range rise_boundary)
open Square (held bend deformation)
variable {P Q : I → Pair}
theorem warm_slide (u : datum z a) (c : clean z) (h : Square.plant z b)
    (v : Continuous P) (w : Continuous Q)
    (x : ∀ t, held z b (P t)) (y : ∀ t, held z b (Q t)) (l : P 0=Q 0) (r : P 1=Q 1)
    (n : ∀ t, Square.separation (P t)≠0) (o : ∀ t, Square.separation (Q t)≠0) :
    slide (pairAt false z) (transport z a ∘ P) (transport z a ∘ Q) := by
  let H := deformation z b 1 P Q
  have s (t : I) : H (0,t)=P t := by
    simp only [H,deformation,bend,Spot.Ordered.Screen.blend0]
    rw [show rise 1 0 t=0 from by simp [rise],(x t).1,(x t).2.1]
  have e (t : I) : H (1,t)=Q t := by
    simp only [H,deformation,bend,Spot.Ordered.Screen.blend1]
    rw [show rise 1 1 t=0 from by simp [rise],(y t).1,(y t).2.1]
  have m (t : I) : H (t,0)=P 0 := by
    simp only [H,deformation,bend,←l,Spot.Ordered.Screen.blend_same]
    rw [show rise 1 t 0=0 from by simp [rise],(x _).1,(x _).2.1]
  have k (t : I) : H (t,1)=P 1 := by
    simp only [H,deformation,bend,←r,Spot.Ordered.Screen.blend_same]
    rw [show rise 1 t 1=0 from by simp [rise],(x _).1,(x _).2.1]
  have J (i : I×I) : (H i).1≠(H i).2 ∧ mold z a (H i).1≠mold z a (H i).2 := by
    rcases i with ⟨i,t⟩
    suffices q : mold z a (H (i,t)).1≠mold z a (H (i,t)).2 from
      ⟨fun r => q (congrArg _ r),q⟩
    intro f
    have g : rise 1 i t=0 := by
      simpa only [H,deformation,bend,Square.atB] using keeps_spare _ _ f
    rcases rise_boundary zero_lt_one g with rfl|rfl|rfl|rfl
    · rw [s] at f;exact avoids _ _ (n _) f
    · rw [e] at f;exact avoids _ _ (o _) f
    · rw [m] at f;exact avoids _ _ (n _) f
    rw [k] at f;exact avoids _ _ (n _) f
  refine ⟨transport z a ∘ H,(transport_c _ _).comp (Square.deformation_c (z:=z) (a:=b) (ε:=1) v w),
    fun t => congrArg (transport z a) (s t),fun t => congrArg (transport z a) (e t),
    fun t => congrArg (transport z a) (m t),fun t => congrArg (transport z a) (k t),?_⟩
  rintro ⟨i,t⟩
  have high : Flags.unit (rise 1 i t) := rise_range zero_lt_one _ _
  exact carries u c (k:=H (i,t))
    ⟨Square.bend_valid h (x t).2.2.1 (y t).2.2.1 i high,
      Square.bend_valid h (x t).2.2.2.1 (y t).2.2.2.1 i ⟨le_rfl,zero_le_one⟩,(J _).1⟩ (J _).2

theorem contracts (u : datum z a) (c : clean z) (h : Square.plant z b) (f g : Bool) :
    slide (pairAt false z) (lap z a b false f g) (fun _ => lap z a b false f g 0) := by
  let P : I → Pair := Square.lap z b false f g
  have x (t : I) : held z b (P t) := by
    obtain ⟨d,v,e⟩ := Square.splice z b false f g t
    rw [show P t= _ from e];exact Square.moves h d v
  have y (t : I) : Square.separation (P t)≠0 := (Square.running h _ _ _ _).2.1
  have q : P 1=P 0 := by simp only [P,_root_.Path.target,_root_.Path.source]
  exact warm_slide u c h (P:=P) (Q:=fun _ => P 0)
    (_root_.Path.continuous _) continuous_const x (fun _ => x 0) rfl q y (fun _ => y 0)
end
end KnotRoundTrip.Next.Overall.Fold
