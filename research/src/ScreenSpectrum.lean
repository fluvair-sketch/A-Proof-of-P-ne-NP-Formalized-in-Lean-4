import ScreenParallel

/-! A single pair of paths realizes any prescribed family of
equal-parity exponents. The horizontal component, all timestamps
and both labels are literally shared, not just homotopic. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

theorem looks_diff {i : ℕ} {p q : Pair} (r : looks i p q) : diff i p=diff i q := by
  rw [diff,diff,r.1.1,r.1.2,r.2.1,r.2.2]

theorem looks_seen {i : ℕ} {p q : Pair} (r : looks i p q) (v : seen i q) : seen i p :=
  distinct.mp ((looks_diff r).trans_ne (distinct.mpr v))

theorem united_valid {w : W} (s : Bool) {V : ℕ → B2.Diagram} (p : sync w V)
    (t : I) : validAt w (united w s V t) := by
  let q := fun i => walk w (site (Z w) i) s (V i) t
  have f (i) (h : i < w.length+1) : planar w (site (Z w) i) (q i) :=
    all_planar (used_axis w h) s (V i) t
  have r := corresponds s p 0 (by omega) t
  exact ⟨inside (comp_ok w (f:=fun i => (q i).1) (fun i h => (f i h).1)),
    inside (comp_ok w (f:=fun i => (q i).2) (fun i h => (f i h).2.1)),
    separate (looks_seen r (f 0 (by omega)).2.2.2.2)⟩

theorem united_advance {w : W} (s : Bool) {V : ℕ → B2.Diagram} (p : sync w V)
    (i : ℕ) (h : i < w.length+1) :
    advance (diff (site (Z w) i) ∘ united w s V) (angular (B2.exp (V i))) := by
  have eq : diff (site (Z w) i) ∘ united w s V =
      diff (site (Z w) i) ∘ walk w (site (Z w) i) s (V i) :=
    funext fun t => looks_diff (corresponds s p i h t)
  rw [eq];exact count (used_axis w h) _ _

structure Simultaneous (w : W) (s : Bool) (V : ℕ → B2.Diagram) (p : I → Pair) : Prop where
  continuous : Continuous p
  start : p 0=pairAt s
  finish : p 1=pairAt (Ordered.finish s (V 0))
  solutions : ∀ t, validAt w (p t)
  views : ∀ i, i < w.length+1 →
    let j := site (Z w) i
    occurs (print true (Z w)) j ∧
    (∀ t, looks j (p t) (walk w j s (V i) t) ∧ seen j (p t)) ∧
    advance (diff j ∘ p) (angular (B2.exp (V i)))

theorem simultaneous {w : W} (s : Bool) {V : ℕ → B2.Diagram} (h : sync w V) :
    Simultaneous w s V (united w s V) := by
  refine ⟨united_c _ _ _,(united_ends s h).1,(united_ends s h).2,united_valid s h,?_⟩
  intro i u
  refine ⟨(used u).2.2 _,fun t => ?_,united_advance s h i u⟩
  have r := corresponds s h i u t
  exact ⟨r,looks_seen r (all_planar (used_axis w u) s (V i) t).2.2.2.2⟩

def word (n : ℕ) (e : ℤ) : B2.Diagram :=
  List.replicate (((n:ℤ)+e)/2).toNat true ++ List.replicate (((n:ℤ)-e)/2).toNat false

theorem repeat_exp (m : ℕ) :
    B2.exp (List.replicate m true)=m ∧ B2.exp (List.replicate m false)= -(m:ℤ) := by
  induction m with
  | zero => simp [B2.exp]
  | succ m ih =>
    simp only [List.replicate_succ,B2.exp,ih.1,ih.2,B2.step,Bool.false_eq_true,ite_true,ite_false]
    omega

theorem width_choice {n : ℕ} {e : ℤ}
    (a : -(n:ℤ)≤e) (b : e≤n) (c : e%2=(n:ℤ)%2) :
    (word n e).length=n ∧ B2.exp (word n e)=e := by
  simp only [word,List.length_append,List.length_replicate,B2.stack,
    (repeat_exp _).1,(repeat_exp _).2]
  omega

def common (w : W) (E : ℕ → ℤ) :=
  ∀ i, i < w.length+1 → E i%2=E 0%2

theorem choose_width {w : W} {E : ℕ → ℤ} (h : common w E) :
    ∃ n : ℕ, ∀ i, i < w.length+1 →
      (word n (E i)).length=n ∧ B2.exp (word n (E i))=E i := by
  let S := Finset.range (w.length+1)
  let b := S.sup (fun i => (E i).natAbs)
  let n := 2*b+((E 0)%2).toNat
  refine ⟨n,fun i u => ?_⟩
  have s : (E i).natAbs≤b := Finset.le_sup (s:=S) (f:=fun k => (E k).natAbs)
    (Finset.mem_range.mpr u)
  have p := h i u
  apply width_choice <;> unfold n <;> omega

theorem spectrum {w : W} {E : ℕ → ℤ} (h : common w E) (s : Bool) :
    ∃ (V : ℕ → B2.Diagram) (p : I → Pair), sync w V ∧ Simultaneous w s V p ∧
      ∀ i, i < w.length+1 →
        B2.exp (V i)=E i ∧ advance (diff (site (Z w) i) ∘ p) (angular (E i)) := by
  obtain ⟨n,b⟩ := choose_width h
  let V := fun i => word n (E i)
  have t : sync w V := fun i u => (b i u).1.trans (b 0 (by omega)).1.symm
  refine ⟨V,_,t,simultaneous s t,fun i u => ⟨(b i u).2,?_⟩⟩
  rw [←(b i u).2];exact united_advance s t i u

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
