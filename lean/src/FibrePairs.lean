import FibreControls

/-! Each guarded clause has a two-wire extension. With its exit
disabled, set the second wires high before the first wires. With
its entry disabled, set the first low before the second wires.
Every simultaneous subset of a round is legitimate. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

def zone (φ : CNF) (n : ℕ) (u : TotalAssignment) :=
  CNF.evalTotal u (CNF.to3Aux n (family φ)).1=true
def off (b : Bool) (u : TotalAssignment) := if b then u 3=false else u 2=false
def change (b d x y f g : Bool) :=
  (f=x ∨ f=(!b)) ∧ (g=y ∨ g=(!b)) ∧
    (if d then (if b then x=false ∧ f=false else y=true ∧ g=true)
     else (if b then g=y else f=x))

theorem step (a e b d x y f g : Bool) (P Q R : Prop)
    (low : if b then a=false else e=false)
    (c : change b d x y f g)
    (u : (a=false ∨ P ∨ x=true) ∧ (x=false ∨ Q ∨ y=true) ∧ (y=false ∨ R ∨ e=false)) :
    (a=false ∨ P ∨ f=true) ∧ (f=false ∨ Q ∨ g=true) ∧ (g=false ∨ R ∨ e=false) := by
  cases b <;> cases d <;> simp [change] at low c <;> grind

theorem pairwise {r : Bool} (h : φ.Is3CNF) (l : 6≤n) (k : Overall.Cap.above n φ)
    (f : zone φ n a) (q : off b a)
    (same : ∀ i<n, u i=a i)
    (go : ∀ j, change b r (a (n+2*j)) (a (n+2*j+1)) (u (n+2*j)) (u (n+2*j+1))) :
    zone φ n u := by
  have lemma_aux {m : ℕ} (φ : CNF) (p : φ.Is3CNF) (w : n≤m)
      (g : zone φ m a) (hops : ∀ j, change b r (a (m+2*j)) (a (m+2*j+1))
        (u (m+2*j)) (u (m+2*j+1))) (d : Overall.Cap.above n φ) :
      zone φ m u := by
    induction φ generalizing m with
    | nil => rfl
    | cons c tail ih =>
      obtain ⟨len,t⟩ := CNF.is3CNF_cons.mp p
      obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
      have val (v) (k : v∈[x,y,z]) :
          Lit.evalTotal u (v.mapVar (·+6))=Lit.evalTotal a (v.mapVar (·+6)) :=
        Lit.evalTotal_eq_of_agree_internal _ (same _ (d _ List.mem_cons_self _ k))
      rw [zone,Overall.Expand.split] at g ⊢
      obtain ⟨g₁,g₂,g₃,t₀⟩ := g
      rw [same 3 (by omega),same 2 (by omega),val x (by simp),val y (by simp),val z (by simp)]
      have s₀ := hops 0
      rw [Nat.mul_zero,Nat.add_zero] at s₀
      have v := step (a 3) (a 2) b r _ _ _ _ _ _ _ q s₀ ⟨g₁,g₂,g₃⟩
      refine ⟨v.1,v.2.1,v.2.2,ih t (by omega) t₀ ?_ (fun _ e _ q =>
        d _ (List.mem_cons_of_mem _ e) _ q)⟩
      intro i
      rw [show m+2+2*i=m+2*(i+1) by omega]
      exact hops (i+1)
  exact lemma_aux φ h le_rfl f go k

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
