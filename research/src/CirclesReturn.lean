import CirclesCycle

/-! Connect the individual windings at one common point in their
own fiber. During each connection the observed pair X,Y stays at
00 and all of the detectors are constant. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}
open Square (Pair)
open Fold (cross)
open Spot.Ordered.Screen (xy xy_c advance angular adv_scale adv_const adv_slit adv_unique angular_inj)
variable {s r : Label m}

def mask (z : W) := {i | N z ≤ i ∧ i<3+N z}
def down (z : W) : Space → Space := Cap.paint (mask z) (fun _ => false)
def basePoint (m : ℕ) := down (panel m true)
  (Cap.roof false (panel m true) (target (panel m true)))
theorem zeroed (z : W) (p : Space) (h : i<3) : localAt z (down z p) i=0 := by
  rw [localAt,down,Cap.paint,ite_eq_left (show i+N z∈mask z from ⟨by omega,by omega⟩)];rfl

theorem corner_down (h : vertex (Expand.form false z) a) :
    vertex (Expand.form true z) (Cap.stamp (mask z) (fun _ => false) a) := by
  let b := Cap.stamp (mask z) (fun _ => false) a
  have l (i) (t : i<N z ∨ 3+N z ≤ i) : b i=a i :=
    ite_eq_right (fun k => by obtain ⟨u,v⟩ := k;omega)
  have e (j) (t : j<3) : inside z b j=false :=
    ite_eq_left (show j+N z∈mask z from ⟨by omega,by omega⟩)
  have v (j) (t : 3≤j) : inside z b j=inside z a j := l _ (.inr (by omega : 3+N z≤j+N z))
  obtain ⟨p,u,g,_⟩ := (Fold.exactly _ _ _).mp h
  have r := Fold.room z
  apply (Fold.exactly _ _ _).mpr
  refine ⟨fun i t => (l i (.inr (by omega))).trans (p _ t),
    transfer u (fun _ t => l _ (.inl t)),?_,?_⟩
  · change Expand.valid true z (inside z b)
    refine ⟨by simp [Square.rule,e 0 (by decide),e 1 (by decide),e 2 (by decide)],
      fun t => (Bool.false_ne_true ((e 1 (by decide)).symm.trans t)).elim,?_,?_⟩
    · rw [v 3 le_rfl,v 4 (by decide)];exact g.2.2.1
    exact Expand.control z (fun t => (v 3 le_rfl).trans t) (fun _ => e 2 (by decide))
      (fun j k => (v j (by omega)).symm) g.2.2.2
  exact fun t => (Bool.false_ne_true ((e 2 (by decide)).symm.trans t)).elim

theorem into_focus (h : p∈Cap.fiber false z (target z)) :
    down z p∈Fold.chamber true z := by
  have r (i) (t : i∈mask z) : N z ≤ i ∧ i≠3+N z := ⟨t.1,t.2.ne⟩
  refine ⟨⟨?_,?_⟩,(Cap.retained r).trans h.2⟩
  · intro i;rw [down,Cap.paint];split
    · exact ⟨le_rfl,zero_le_one⟩
    exact h.1.1 i
  intro a c
  obtain ⟨w,u,rfl⟩ := Cap.lift_corner (U:=mask z) (b:=fun _ => false) (p:=p) c
  exact corner_down (z:=z) (h.1.2 w u)

theorem fixed (h : p∈Fold.chamber true z) (x : localAt z p 1=0)
    (y : localAt z p 2=0) : down z p=p := by
  have a : localAt z p 0=0 :=
    (Fold.phase h.1).1 (by rw [y];norm_num) (by rw [x];norm_num)
  funext i;rw [down,Cap.paint];split
  · rename_i t
    obtain ⟨l,r⟩ := t
    have g : i=0+N z ∨ i=1+N z ∨ i=2+N z := by omega
    rcases g with rfl|rfl|rfl
    · exact a.symm
    · exact x.symm
    exact y.symm
  rfl

theorem readings (s : Label m) (p : Space) : probe s (down (panel m true) p)=1 := by
  simp only [probe,zeroed _ _ (by decide : 2<3),zeroed _ _ (by decide : 1<3)]
  apply Complex.ext <;> simp [Spot.Ordered.Screen.xy_re,Spot.Ordered.Screen.xy_im]

theorem corridor (h : p∈focus m) (x : localAt (panel m true) p 1=0)
    (y : localAt (panel m true) p 2=0) :
    ∃ P : _root_.Path p (basePoint m), (∀ t, P t∈focus m) ∧
      ∀ s : Label m, ∀ t, probe s (P t)=1 := by
  let z := panel m true
  have k : p∈Cap.fiber false z (target z) :=
    ⟨Cap.change h.1 (fun v => v.1 y) false,h.2⟩
  obtain ⟨H,c,a,l,r⟩ := Cap.total false z {target z}
  let b : Cap.Sample false z {target z} := ⟨p,k⟩
  let f := fun t : I => down z (H (t,b))
  have u : Continuous f := (Cap.continuous_paint _ _).comp
    (c.comp (continuous_id.prodMk continuous_const))
  have e : f 0=p := (congrArg (down z) (l b)).trans (fixed h x y)
  have v : f 1=basePoint m := by
    rw [show f 1=down z (H (1,b)) from rfl,r b]
    exact congrArg (down z ∘ Cap.roof false z) h.2
  exact ⟨⟨⟨f,u⟩,e,v⟩,fun t => into_focus (a (t,b)),fun s t => readings s _⟩
end
end KnotRoundTrip.Next.Overall.Circles
