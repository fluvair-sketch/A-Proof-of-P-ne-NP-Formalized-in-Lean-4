import OrderClosed

/-! Simultaneous deformation, stronger than a path chosen separately
for each witness. The parameter is real; legality, the projection and
pointwise stationarity on the chosen section are imposed on [0,1].
The maps are jointly continuous in the parameter and the point. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT
open Chambers.Geo (Space cube)
open Elevator.Middle (W)
open scoped Classical
noncomputable section
namespace Flow

abbrev Map := Space → Space
def reset (z : W) : Map := put z ∘ proj z
def stable (z : W) (S : Set Space) (x y : Space) :=
  y∈S ∧ proj z y=proj z x ∧ (x=reset z x → y=x)
def moves (z : W) (S : Set Space) (F G : Map) :=
  ∃ H : ℝ × S → Space, Continuous H ∧
    ∀ x : S, H (0,x)=F x ∧ H (1,x)=G x ∧
      ∀ t∈Set.Icc (0:ℝ) 1, stable z S x (H (t,x))
def contracts (z : W) (S : Set Space) := moves z S (reset z) id

variable {S : Set Space} {z : W} {F G R : Map}

theorem trans (u : moves z S F G) (v : moves z S G R) : moves z S F R := by
  obtain ⟨H,a,p⟩ := u
  obtain ⟨J,b,q⟩ := v
  let l := fun x : ℝ × S => H (2*x.1,x.2)
  let r := fun x : ℝ × S => J (2*x.1-1,x.2)
  have cl : Continuous l :=
    a.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have cr : Continuous r :=
    b.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd)
  have same : ∀ x : ℝ × S, x.1=1/2 → l x=r x := by
    intro x h;unfold l r
    rw [show 2*x.1=1 by linarith,sub_self,(p _).2.1,(q _).1]
  refine ⟨fun x => if x.1≤1/2 then l x else r x,
    Continuous.if_le cl cr continuous_fst continuous_const same,?_⟩
  intro x
  simp only [l,r]
  refine ⟨?_,?_,?_⟩
  · rw [ite_eq_left (by norm_num : (0:ℝ)≤1/2),mul_zero,(p _).1]
  · rw [ite_eq_right (by norm_num : ¬(1:ℝ)≤1/2),show 2*(1:ℝ)-1=1 by norm_num,(q _).2.1]
  intro t h
  obtain ⟨lo,hi⟩ := h
  split
  · exact (p x).2.2 _ ⟨by linarith,by linarith⟩
  exact (q x).2.2 _ ⟨by linarith,by linarith⟩

theorem congr {F' G' : Map} (u : moves z S F G)
    (e : ∀ x∈S, F x=F' x) (v : ∀ x∈S, G x=G' x) : moves z S F' G' := by
  obtain ⟨H,h,t⟩ := u
  exact ⟨H,h,fun x => ⟨(t x).1.trans (e _ x.2),(t x).2.1.trans (v _ x.2),(t x).2.2⟩⟩

structure Stage (z : W) (S : Set Space) (F : Map) : Prop where
  cont : Continuous F
  acts : ∀ p∈S, stable z S p (F p)

theorem identity (z : W) (S : Set Space) : Stage z S id :=
  ⟨continuous_id,fun _ h => ⟨h,rfl,fun _ => rfl⟩⟩

theorem stutter (u : Stage z S F) : moves z S F F :=
  ⟨fun t => F t.2,u.cont.comp (continuous_subtype_val.comp continuous_snd),
    fun x => ⟨rfl,rfl,fun _ _ => u.acts _ x.2⟩⟩

theorem one {φ : CNF} (u : Stage z (cube φ) F) (v : Stage z (cube φ) G) {j : ℕ}
    (step : ∀ x∈cube φ, ∀ i, i≠j → F x i=G x i) : moves z (cube φ) F G := by
  let H := fun w : ℝ × (cube φ) => fun i => (1-w.1)*F w.2 i+w.1*G w.2 i
  have c : Continuous H := by
    refine continuous_pi fun i => ?_
    have read := (continuous_apply i : Continuous (fun x : Space => x i))
    have a : Continuous (fun w : ℝ × (cube φ) => (w.2:Space)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub continuous_fst).mul (read.comp (u.cont.comp a))).add
      (continuous_fst.mul (read.comp (v.cont.comp a)))
  refine ⟨H,c,fun w => ⟨by funext i;simp [H],by funext i;simp [H],?_⟩⟩
  intro t p
  obtain ⟨a,b,f⟩ := u.acts w w.2
  obtain ⟨d,e,g⟩ := v.acts w w.2
  obtain ⟨inside,h⟩ := Chambers.Geo.along a.1 d.1 ⟨t,p⟩
  have mid : Chambers.Geo.between (F w) (G w) (H (t,w)) := h
  refine ⟨convex_edge a d (step _ w.2) mid inside,?_,?_⟩
  · have r := b.trans e.symm
    rw [←b]
    funext i
    by_cases q : i<n z
    · have x := congrFun r i
      simp only [proj,ite_eq_left q] at x ⊢
      exact mid _ x
    simp only [proj,ite_eq_right q]
  intro h
  funext i
  exact (mid i (congrFun ((f h).trans (g h).symm) i)).trans (congrFun (f h) i)

end Flow
end
end KnotRoundTrip.Next.Spot
