import ScreenShell
import ScreenOdd

/-! A concrete cubical form of Borsuk–Ulam in dimension two.
The planar reading may be nonlinear and depend on the entire
printed instance. Its domain need only include the cubical boundary. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

def surface3 := {q : Triple | box3 q ∧ border q}
theorem flip_end {x : ℝ} (e : endValue x) : endValue (1-x) := by
  rcases e with rfl|rfl
  · exact .inr (sub_zero _)
  exact .inl (sub_self _)

theorem flip_surface {q : Triple} (h : q∈surface3) : flip q∈surface3 := by
  refine ⟨on_other h.1,?_⟩
  rcases h.2 with e|e|e
  · exact .inl (flip_end e)
  · exact .inr (.inl (flip_end e))
  exact .inr (.inr (flip_end e))

theorem antipodes {D : Triple → ℂ} (c : ContinuousOn D surface3)
    (r : ∀ p∈surface3, D (flip p)= -D p) : ∃ p∈surface3, D p=0 := by
  let H := D ∘ shell
  have h (x : I×I) : shell x∈surface3 := shell_ok x.1 x.2
  have v : Continuous H := c.comp_continuous shell_c h
  have a (s) : H (s,0)=H (0,0) := congrArg D (shell_left _)
  have b (s) : H (s,1)=H (0,1) := congrArg D (shell_right _)
  have f (t) : H (1,t)= -H (0,σ t) := by
    rw [show H (1,t)=D (shell (1,t)) from rfl,opposite,r _ (shell_ok _ _)]
    rfl
  obtain ⟨x,n⟩ := odd_zero v a b f
  exact ⟨_,h x,n⟩

theorem collision {F : Triple → ℂ} (c : ContinuousOn F surface3) :
    ∃ p∈surface3, F p=F (flip p) := by
  have k : ContinuousOn (fun p => F p-F (flip p)) surface3 :=
    c.sub (c.comp flip_c.continuousOn (fun _ h => flip_surface h))
  obtain ⟨p,h,r⟩ := antipodes k (fun x _ => by simp [flip_twice])
  exact ⟨p,h,sub_eq_zero.mp r⟩

variable {w : W} {i j : ℕ}

def embed (i j : ℕ) (v : Triple) := adjust j v.2.2 (sheet i v.1 v.2.1)
theorem embed_c (i j : ℕ) : Continuous (embed i j) :=
  adjust_c _ (continuous_snd.comp continuous_snd)
    (sheet_cont _ continuous_fst (continuous_fst.comp continuous_snd))

theorem embed_ok (a : axis w i) (b : axis w j) {q : Triple} (p : box3 q) :
    embed i j q∈after true (Z w) 0 :=
  inside (adjust_ok b p.2.2 (sheet_ok a p.1 p.2.1))

theorem axes (a : axis w i) (b : axis w j) (e : i≠j) (q : Triple) :
    embed i j q 2=q.1 ∧ embed i j q i=q.2.1 ∧ embed i j q j=q.2.2 := by
  have m : 2≠j := by have := b.1;omega
  simp [embed,adjust,Function.update_of_ne m,Function.update_of_ne e,
    sheet_axis a.1,sheet_switch]

def oppositeBit (x y : ℝ) := (x=0 ∧ y=1) ∨ (x=1 ∧ y=0)
theorem extreme {x : ℝ} (h : endValue x) : oppositeBit x (1-x) := by
  rcases h with rfl|rfl <;> simp [oppositeBit]

def separated (i j : ℕ) (p q : Space) :=
  ∃ k, (k=2 ∨ k=i ∨ k=j) ∧ oppositeBit (p k) (q k)

theorem wide (a : axis w i) (b : axis w j) (e : i≠j) {v : Triple} (u : border v) :
    separated i j (embed i j v) (embed i j (flip v)) := by
  obtain ⟨x,y,z⟩ := axes a b e v
  obtain ⟨f,g,h⟩ := axes a b e (flip v)
  rcases u with l|l|l
  · exact ⟨2,.inl rfl,by rw [x,f];exact extreme l⟩
  · exact ⟨i,.inr (.inl rfl),by rw [y,g];exact extreme l⟩
  exact ⟨j,.inr (.inr rfl),by rw [z,h];exact extreme l⟩

theorem separated_ne {p q : Space} (u : separated i j p q) : p≠q := by
  rintro rfl
  obtain ⟨k,_,v⟩ := u
  rcases v with v|v <;> linarith [v.1,v.2]

theorem unavoidable (a : axis w i) (b : axis w j) (e : i≠j)
    {F : Space → ℂ} (c : ContinuousOn F (after true (Z w) 0)) :
    ∃ p∈after true (Z w) 0, ∃ q∈after true (Z w) 0, separated i j p q ∧ p≠q ∧ F p=F q := by
  have t : ContinuousOn (F ∘ embed i j) surface3 :=
    c.comp (embed_c _ _).continuousOn (fun _ u => embed_ok a b u.1)
  obtain ⟨v,r,d⟩ := collision t
  have p := wide a b e r.2
  exact ⟨_,embed_ok a b r.1,_,embed_ok a b (on_other r.1),p,separated_ne p,d⟩

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
