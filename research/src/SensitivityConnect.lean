import FibreRegular

/-! Any two vertices of a nonexceptional fibre are connected
by single-coordinate moves. We prove the equivalent constancy
of every binary colouring constant on edges, retaining the real
finite width. No regularity of the colouring is assumed. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Fibre (latched quiet settled middle)
variable {A B : TotalAssignment → Prop} {U : Set ℕ} {F : TotalAssignment → Bool} {p : Slot}

def edge (n : ℕ) (A : TotalAssignment → Prop) (F : TotalAssignment → Bool) :=
  (∀ u v, (∀ i<n, u i=v i) → F u=F v) ∧
    ∀ u v, A u → A v → Chambers.near u v → F u=F v

theorem mix (e : edge n A F)
    (h : ∀ x, (∀ i, x i=u i ∨ x i=v i) → A x) : F u=F v := by
  let X := fun j i => if i<j then v i else u i
  have a (j : ℕ) : A (X j) := h _ (fun i => by unfold X;split <;> simp)
  have w (j : ℕ) : F u=F (X j) := by
    induction j with
    | zero => simp [X]
    | succ j t =>
      refine t.trans (e.2 _ _ (a _) (a _) ⟨j,fun i k => ?_⟩)
      simp only [X,show i<j+1 ↔ i<j by omega]
  exact (w n).trans (e.1 _ _ (fun _ k => ite_eq_left k))

theorem paint (e : edge n A F)
    (f : ∀ V⊆U, A (stamp V a u)) : F u=F (stamp U a u) := by
  refine mix e (fun v x => ?_)
  let V := {i | i∈U ∧ v i=a i}
  have k : v=stamp V a u := by
    funext i
    rw [stamp]
    split
    · next h => exact h.2
    next h =>
      rcases x i with q|q
      · exact q
      by_cases g : i∈U
      · exact (h ⟨g,q.trans (ite_eq_left g)⟩).elim
      exact q.trans (ite_eq_right g)
  exact k.symm ▸ f V (fun _ h => h.1)

theorem normalize (e : edge n (ok z p) F) (h : ok z p u) (d : p≠peak) :
    ∃ a, settled z p a ∧ F u=F a := by
  let c := Fibre.control z p
  let y := stamp (Fibre.latch z) c u
  let a := stamp (Fibre.ends z) c y
  let v := stamp (Fibre.lamp z (Fibre.beta p)) (Fibre.ink p) a
  let w := stamp (Fibre.lamp z (!(Fibre.beta p))) (Fibre.ink p) v
  have one : latched z p y :=
    ⟨Fibre.mode h (Set.Subset.refl _),Fibre.marked_now _ _ _⟩
  have two : quiet z p a :=
    ⟨(Fibre.finish one.1 one.2 (Set.Subset.refl _)).1,Fibre.done one.2⟩
  have three : middle z p v := Fibre.first_round d two
  have ey : F u=F y := paint e (U:=Fibre.latch z) (a:=c) (u:=u)
    (fun _ k => Fibre.mode h k)
  have ea : F y=F a := paint e (U:=Fibre.ends z) (a:=c) (u:=y)
    (fun _ k => (Fibre.finish one.1 one.2 k).1)
  have ev : F a=F v := paint e (U:=Fibre.lamp z (Fibre.beta p)) (a:=Fibre.ink p) (u:=a)
    (fun _ k => (Fibre.next (r:=false) d two k (by simp)).1)
  have ew : F v=F w := paint e (U:=Fibre.lamp z (!(Fibre.beta p))) (a:=Fibre.ink p) (u:=v)
    (fun _ k => (Fibre.passed d three k).1.1)
  exact ⟨w,Fibre.second_round d three,ey.trans (ea.trans (ev.trans ew))⟩

theorem connected (d : p≠peak) (e : edge n (ok z p) F)
    (h : ok z p u) (g : ok z p v) : F u=F v := by
  obtain ⟨a,k,y⟩ := normalize e h d
  obtain ⟨b,t,q⟩ := normalize e g d
  refine y.trans (Eq.trans ?_ q.symm)
  refine mix e (fun c l => (Fibre.independent (z:=z) (a:=c) d (fun i => ?_)).1.1)
  exact (l i).elim (fun p => ⟨a,k,p⟩) (fun p => ⟨b,t,p⟩)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
