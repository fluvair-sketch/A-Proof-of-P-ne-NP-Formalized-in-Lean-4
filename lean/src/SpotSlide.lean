import SpotSpace

/-! A continuous move changing one unobserved real coordinate
does not leave a cubical fiber. Build an explicit sequence of
such moves to the zero section on the switch-off chamber. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex zero)
open Chambers.Geo (Space unit corner cube pick draw between)
open scoped Classical
noncomputable section
variable {s : Bool} {z : W} {p q y : Space} {φ : CNF}

def clip (z : W) (k : ℕ) (p : Space) : Space :=
  fun i => if keep z k i then p i else 0

theorem clips (h : p∈fiber s z y) (d : p 2=0) (k : ℕ) :
    clip z k p∈fiber s z y := by
  refine ⟨⟨fun i => ?_,fun b u => ?_⟩,?_⟩
  · rw [clip];split
    · exact h.1.1 _
    exact ⟨le_rfl,zero_le_one⟩
  · let a := fun i => if keep z k i then b i else pick p i
    have ok : corner p a := by
      intro i
      by_cases m : keep z k i
      · simpa only [a,clip,ite_eq_left m] using u i
      simpa only [a,ite_eq_right m] using Chambers.Geo.round p i
    have t : erase z k a=b := by
      funext i
      by_cases m : keep z k i
      · simp only [erase,a,ite_eq_left m]
      rw [erase,ite_eq_right m]
      exact ((u i).1 (ite_eq_right m)).symm
    exact t ▸ still (h.1.2 a ok) ((ok 2).1 d) k
  rw [←h.2]
  funext i
  by_cases m : i<n z
  · have u : keep z k (i+cut z) := .inr ⟨by omega,by omega⟩
    simp only [proj,clip,ite_eq_left m,ite_eq_left u]
  simp only [proj,ite_eq_right m]

theorem convex_edge (u : p∈cube φ) (v : q∈cube φ) {j : ℕ}
    (near : ∀ i, i≠j → p i=q i) {r : Space} (d : between p q r) (ok : unit r) :
    r∈cube φ := by
  refine ⟨ok,fun a c => ?_⟩
  have off (i : ℕ) (n : i≠j) : (p i=0 → a i=false) ∧ (p i=1 → a i=true) := by
    have e := c i
    rw [d i (near i n)] at e
    exact e
  by_cases t : (p j=0 → a j=false) ∧ (p j=1 → a j=true)
  · apply u.2
    intro i
    by_cases m : i=j
    · subst i;exact t
    exact off _ m
  apply v.2
  intro i
  by_cases m : i=j
  · subst i
    have w : p j≠q j := by
      intro e;apply t
      have a' := c j
      rw [d _ e] at a';exact a'
    cases ha : a j <;> simp only [ha,imp_true_iff,Bool.false_eq_true,Bool.true_eq_false,
      imp_false,and_true,true_and] at t ⊢ <;> exact fun e => w ((not_not.mp t).trans e.symm)
  rw [←near i m];exact off i m

theorem segment (u : p∈fiber s z y) (v : q∈fiber s z y) {j : ℕ}
    (h : ∀ i, i≠j → p i=q i) : JoinedIn (fiber s z y) p q := by
  refine ⟨Chambers.Geo.line _ _,fun t => ?_⟩
  obtain ⟨ok,d⟩ := Chambers.Geo.along u.1.1 v.1.1 t
  refine ⟨convex_edge u.1 v.1 h d ok,?_⟩
  have e := u.2.trans v.2.symm
  rw [←u.2]
  funext i
  by_cases m : i<n z
  · have b := congrFun e i
    simp only [proj,ite_eq_left m] at b ⊢
    exact d _ b
  simp only [proj,ite_eq_right m]

theorem beginning (h : p∈fiber s z y) : clip z 0 p=put z y := by
  rw [←h.2]
  funext i
  have u : i-cut z<n z ↔ i<cut z+n z := by
    have pos : 0<n z := Nat.succ_pos _
    omega
  by_cases a : i<cut z
  · simp [clip,keep,window,put,a,not_le_of_gt a]
  simp only [clip,keep,window,put,proj,Nat.not_lt_zero,false_or,le_of_not_gt a,true_and,
    ite_eq_right a,Nat.sub_add_cancel (le_of_not_gt a),u]

theorem end_at (h : p∈fiber s z y) : clip z (width (form s z)) p=p := by
  funext i
  unfold clip;split
  · rfl
  next a => exact (Chambers.Geo.finite_support h.1 i (le_of_not_gt fun t => a (.inl t))).symm

theorem lift_path (h : p∈fiber s z y) (d : p 2=0) : JoinedIn (fiber s z y) (put z y) p := by
  have go (k : ℕ) : JoinedIn (fiber s z y) (put z y) (clip z k p) := by
    induction k with
    | zero =>
      have e := clips h d 0
      rw [beginning h] at e ⊢
      exact JoinedIn.refl e
    | succ k ih =>
      apply ih.trans
      refine segment (clips h d k) (clips h d (k+1)) (j:=k) ?_
      intro i t
      have e : keep z k i ↔ keep z (k+1) i :=
        or_congr (show i<k ↔ i<k+1 by omega) Iff.rfl
      by_cases m : keep z k i
      · rw [clip,clip,ite_eq_left m,ite_eq_left (e.mp m)]
      rw [clip,clip,ite_eq_right m,ite_eq_right (mt e.mpr m)]
  exact end_at h ▸ go (width (form s z))

end
end KnotRoundTrip.Next.Spot
