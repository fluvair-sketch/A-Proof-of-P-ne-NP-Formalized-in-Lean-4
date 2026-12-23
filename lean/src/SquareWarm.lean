import SquareLap
import ScreenBlend

/-! On the warm board the same observed lap contracts in the
full ordered configuration space. At intermediate times a spare
coordinate keeps the travelers apart; its excursion can be made
arbitrarily small. The two labeled endpoints never move. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}
open Spot.Ordered.Screen (advance adv_slit adv_unique adv_scale adv_fixed angular rotation xy xy_c slide)
variable {f g s : Bool}

open Spot.Ordered.Screen (blend blend_c blend_ok rise rise_c rise_range rise_boundary)
def row (z : W) (a : TotalAssignment) (p : Space) := sheet z a (p 2) (p 1) 0 0=p
def held (z : W) (a : TotalAssignment) (p : Pair) :=
  row z a p.1 ∧ row z a p.2 ∧ validAt false z p
def bend (z : W) (a : TotalAssignment) (s : I) (b : ℝ) (p q : Space) :=
  sheet z a (blend s (p 2) (q 2)) (blend s (p 1) (q 1)) 0 b
def deformation (z : W) (a : TotalAssignment) (ε : ℝ) (P Q : I → Pair) (x : I×I) : Pair :=
  (bend z a x.1 (rise ε x.1 x.2) (P x.2).1 (Q x.2).1,
   bend z a x.1 0 (P x.2).2 (Q x.2).2)
variable {P Q : I → Pair} {ε : ℝ}
theorem bend_c {p q : I×I → Space} {b : I×I → ℝ}
    (x : Continuous p) (y : Continuous q) (t : Continuous b) :
    Continuous (fun v => bend z a v.1 (b v) (p v) (q v)) :=
  continuous_sheet _ _ (blend_c continuous_fst ((continuous_apply _).comp x)
    ((continuous_apply _).comp y)) (blend_c continuous_fst
    ((continuous_apply _).comp x) ((continuous_apply _).comp y)) continuous_const t
theorem deformation_c (v : Continuous P) (w : Continuous Q) :
    Continuous (deformation z a ε P Q) :=
  (bend_c (continuous_fst.comp (v.comp continuous_snd)) (continuous_fst.comp (w.comp continuous_snd))
    (rise_c _)).prodMk (bend_c (continuous_snd.comp (v.comp continuous_snd))
      (continuous_snd.comp (w.comp continuous_snd)) continuous_const)
theorem bend_valid (h : plant z a) (v : p∈fiber false z 0) (w : q∈fiber false z 0)
    (s : I) {b : ℝ} (k : Flags.unit b) : bend z a s b p q∈fiber false z 0 :=
  symmetric h (blend_ok _ (v.1.1 _) (w.1.1 _)) (blend_ok _ (v.1.1 _) (w.1.1 _)) k

theorem fit (h : plant z a) (p : 0<ε) (u : ε≤1) (c : Continuous P) (w : Continuous Q)
    (x : ∀ t, held z a (P t)) (y : ∀ t, held z a (Q t)) (l : P 0=Q 0) (r : P 1=Q 1) :
    slide (validAt false z) P Q := by
  let H := deformation z a ε P Q
  have s (t : I) : H (0,t)=P t := by
    simp only [H,deformation,bend,Spot.Ordered.Screen.blend0]
    rw [show rise ε 0 t=0 from by simp [rise],(x t).1,(x t).2.1]
  have e (t : I) : H (1,t)=Q t := by
    simp only [H,deformation,bend,Spot.Ordered.Screen.blend1]
    rw [show rise ε 1 t=0 from by simp [rise],(y t).1,(y t).2.1]
  have m (t : I) : H (t,0)=P 0 := by
    simp only [H,deformation,bend,←l,Spot.Ordered.Screen.blend_same]
    rw [show rise ε t 0=0 from by simp [rise],(x _).1,(x _).2.1]
  have n (t : I) : H (t,1)=P 1 := by
    simp only [H,deformation,bend,←r,Spot.Ordered.Screen.blend_same]
    rw [show rise ε t 1=0 from by simp [rise],(x _).1,(x _).2.1]
  refine ⟨H,deformation_c c w,s,e,m,n,?_⟩
  rintro ⟨v,t⟩
  have h0 := rise_range p v t
  refine ⟨bend_valid h (x t).2.2.1 (y t).2.2.1 v ⟨h0.1,h0.2.trans u⟩,
    bend_valid h (x t).2.2.2.1 (y t).2.2.2.1 v ⟨le_rfl,zero_le_one⟩,?_⟩
  intro q
  have f : rise ε v t=0 := by
    have k := congrFun q (Spot.spare z)
    simpa only [H,deformation,bend,atB] using k
  have clash : (H (v,t)).1=(H (v,t)).2 := q
  rcases rise_boundary p f with rfl|rfl|rfl|rfl
  · rw [s] at clash;exact (x _).2.2.2.2 clash
  · rw [e] at clash;exact (y _).2.2.2.2 clash
  · rw [m] at clash;exact (x _).2.2.2.2 clash
  rw [n] at clash;exact (x _).2.2.2.2 clash

theorem moves (h : plant z a) (f : Bool) (t : I) : held z a (move z a false f t) :=
  ⟨rfl,rfl,real h _ f t⟩
theorem warm_slide (h : plant z a) (f g : Bool) :
    slide (validAt false z) (move z a false f) (move z a false g) :=
  fit h zero_lt_one le_rfl (move_c _ _ _ _) (move_c _ _ _ _)
    (moves h f) (moves h g) (same_ends _ _ _ _ _).1 (same_ends _ _ _ _ _).2

theorem contracts (h : plant z a) (p : 0<ε) (u : ε≤1) (f g : Bool) :
    slide (validAt false z) (lap z a false f g) (fun _ => move z a false true 0) := by
  refine fit h p u (_root_.Path.continuous _) continuous_const ?_ (fun _ => moves h _ _)
    (_root_.Path.source _) (_root_.Path.target _)
  intro t
  obtain ⟨b,v,e⟩ := splice z a false f g t
  rw [e];exact moves h b v
end
end KnotRoundTrip.Next.Square
