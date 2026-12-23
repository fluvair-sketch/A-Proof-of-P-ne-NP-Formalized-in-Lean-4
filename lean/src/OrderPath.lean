import OrderEndpoints

/-! Anchor the geometric experiment at Boolean vertices. The two
strands begin precisely at the section and at the peak, projected
to the switch and a named free height coordinate. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section

def arch (b : Bool) (t : I) : ℝ := if b then 2*(t:ℝ)*(1-(t:ℝ)) else 0
def pathL (b : Bool) (t : I) : ℝ × ℝ := ((t:ℝ),arch b t)
def pathR (b : Bool) (t : I) : ℝ × ℝ := (1-(t:ℝ),arch (!b) t)
def drawAt (w : W) := motion true ∘ tile (Free.board w) plainPoint
def u (w : W) (b : Bool) : Strand := drawAt w ∘ pathL b
def v (w : W) (b : Bool) : Strand := drawAt w ∘ pathR b

theorem fixed_coordinate (d : Bool) (p : Space) {i : ℕ} (h : 2≤ i) :
    motion d p i=p i := by
  rw [motion,ite_eq_right];unfold flipAt;omega

theorem retraction (d : Bool) (p : Space) (z : W) :
    view (spare z) (motion d p)=view (spare z) p := by
  rw [view,view,fixed_coordinate _ _ le_rfl,fixed_coordinate _ _ (space z).1.le]

theorem plane (w : W) :
    Continuous (drawAt w) ∧
    (∀ q, view (spare (Free.board w)) (drawAt w q)=q) ∧
    (∀ q : ℝ × ℝ, q.1∈Set.Icc (0:ℝ) 1 → q.2∈Set.Icc (0:ℝ) 1 →
      drawAt w q∈after true (Free.board w) 0) := by
  exact ⟨(continuous _).comp (continuous_tile _ _),
    fun q => (retraction _ _ _).trans (screen _ _ _),fun q h t => by
      rw [←(carried true _ _).1];exact ⟨_,square_here w q h t,rfl⟩⟩

theorem arch_bounds (b : Bool) (t : I) : arch b t∈Set.Icc (0:ℝ) 1 := by
  have h := t.property.1
  have l := t.property.2
  have r := sq_nonneg ((t:ℝ)-1/2)
  cases b
  · exact ⟨le_rfl,zero_le_one⟩
  change 0≤2*(t:ℝ)*(1-(t:ℝ)) ∧ 2*(t:ℝ)*(1-(t:ℝ))≤1
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr l),by nlinarith⟩

theorem arch_c (b : Bool) : Continuous (arch b) := by
  cases b
  · exact continuous_const
  exact (continuous_const.mul continuous_subtype_val).mul
    (continuous_const.sub continuous_subtype_val)

structure Twist (w : W) (b : Bool) : Prop where
  paths : Continuous (u w b) ∧ Continuous (v w b)
  source : u w b 0=base true ∧ v w b 0=peakPoint
  target : u w b 1=peakPoint ∧ v w b 1=base true
  admissible : ∀ t, u w b t∈after true (Free.board w) 0 ∧ v w b t∈after true (Free.board w) 0
  space : ∀ t, u w b t≠v w b t
  cross : ∀ t, u w b t 2=v w b t 2 ↔ (t:ℝ)=1/2
  sign : ∀ t, u w b t 2=v w b t 2 →
    (u w b t (spare (Free.board w))>v w b t (spare (Free.board w)) ↔ b=true)

theorem both (w : W) (b : Bool) : Twist w b := by
  obtain ⟨f,h,g⟩ := plane w
  obtain ⟨l,r⟩ := tile_points w
  have pu (t) := h (pathL b t)
  have pv (t) := h (pathR b t)
  have x (t) : u w b t 2=v w b t 2 ↔ (t:ℝ)=1/2 := by
    have a : u w b t 2=(t:ℝ) := congrArg Prod.fst (pu t)
    have c : v w b t 2=1-(t:ℝ) := congrArg Prod.fst (pv t)
    rw [a,c,transverse]
  have y (t) (e : u w b t 2=v w b t 2) :
      let i := spare (Free.board w)
      u w b t i≠v w b t i ∧ (u w b t i>v w b t i ↔ b=true) := by
    have a : u w b t (spare (Free.board w))=arch b t := congrArg Prod.snd (pu t)
    have c : v w b t (spare (Free.board w))=arch (!b) t := congrArg Prod.snd (pv t)
    dsimp only
    rw [a,c]
    cases b <;> norm_num [arch,(x t).mp e]
  have lc : Continuous (pathL b) := continuous_subtype_val.prodMk (arch_c b)
  have rc : Continuous (pathR b) :=
    (continuous_const.sub continuous_subtype_val).prodMk (arch_c (!b))
  refine ⟨⟨f.comp lc,f.comp rc⟩,?_,?_,?_,fun t eq =>
    (y t (congrFun eq 2)).1 (congrFun eq _),x,fun t e => (y _ e).2⟩
  · simp [u,v,drawAt,pathL,pathR,arch,l,r]
  · simp [u,v,drawAt,pathL,pathR,arch,l,r]
  intro t
  have m : 1-(t:ℝ)∈Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩
  exact ⟨g _ t.property (arch_bounds b t),g _ m (arch_bounds (!b) t)⟩

end
end KnotRoundTrip.Next.Spot.Ordered
