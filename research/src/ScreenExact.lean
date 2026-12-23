import ScreenSpectrum

/-! The common endpoint parity is the only limitation, even if the
upper bound is tested against arbitrary continuous paths of valid
states, not just paths built from braid words. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section
open scoped Real

def sign (s : Bool) : ℂ := if s then -1 else 1
theorem pair_diff {i : ℕ} (h : 3 < i) (s : Bool) : diff i (pairAt s)=sign s := by
  rw [pairAt,←base_sheet i,←peak_sheet i]
  cases s <;> simp [sign,diff,sheet_switch,sheet_axis h,xy]

theorem same_parity {e f : ℤ} (h : Complex.exp (angular e)=Complex.exp (angular f)) :
    e%2=f%2 := by
  obtain ⟨z,g⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have p : e=f+z*2 := by
    apply angular_inj
    rw [g]
    simp only [angular,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  omega

theorem invariant {s d : Bool} {i : ℕ} {p : I → Pair} {e : ℤ} (m : 3 < i)
    (a : p 0=pairAt s) (b : p 1=pairAt d) (r : advance (diff i ∘ p) (angular e)) :
    Complex.exp (angular e)=sign d/sign s := by
  obtain ⟨u,_,q,x⟩ := r
  rw [←x,Complex.exp_sub,q,q,Function.comp_apply,Function.comp_apply,b,a,pair_diff m,pair_diff m]

def realizes (w : W) (s : Bool) (E : ℕ → ℤ) (p : I → Pair) : Prop :=
  Continuous p ∧ p 0=pairAt s ∧ (∃ d, p 1=pairAt d) ∧ (∀ t, validAt w (p t)) ∧
  ∀ i, i < w.length+1 →
    let j := site (Z w) i
    occurs (print true (Z w)) j ∧ (∀ t, seen j (p t)) ∧ advance (diff j ∘ p) (angular (E i))

theorem parity_only (w : W) (s : Bool) (E : ℕ → ℤ) :
    (∃ p, realizes w s E p) ↔ common w E := by
  constructor
  · rintro ⟨p,_,a,⟨d,b⟩,_,h⟩ i u
    have step (j) (v : j < w.length+1) :=
      invariant (position (Z w) j) a b (h j v).2.2
    exact same_parity ((step i u).trans (step 0 (by omega)).symm)
  intro v
  obtain ⟨V,p,_,t,g⟩ := spectrum v s
  exact ⟨p,t.continuous,t.start,⟨_,t.finish⟩,t.solutions,fun i u =>
    ⟨(t.views i u).1,fun r => ((t.views i u).2.1 r).2,(g i u).2⟩⟩

def examples (e f : ℤ) (i : ℕ) := if i=0 then e else f

theorem two (w : W) (l : 1≤w.length) (e f : ℤ) :
    (∃ p : I → Pair, Continuous p ∧ p 0=pairAt false ∧ (∃ d, p 1=pairAt d) ∧
      (∀ t, validAt w (p t)) ∧
      advance (diff (site (Z w) 0) ∘ p) (angular e) ∧
      advance (diff (site (Z w) 1) ∘ p) (angular f)) ↔ e%2=f%2 := by
  constructor
  · rintro ⟨p,_,a,⟨d,b⟩,_,u,v⟩
    exact same_parity ((invariant (position _ _) a b u).trans
      (invariant (position _ _) a b v).symm)
  intro same
  have h : common w (examples e f) := by
    intro i _
    by_cases x : i=0
    · rw [x]
    simp [examples,x,same]
  obtain ⟨p,c,a,b,k,q⟩ := (parity_only _ false _).mpr h
  exact ⟨p,c,a,b,k,(q 0 (by omega)).2.2,(q 1 (by omega)).2.2⟩

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
