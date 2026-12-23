import TurnWords

/-! Balanced real concatenation of the address blocks. All leaves
start and end on the same two actual occupied high seats, in
the same order. Leaves receive equal lengths of time. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

open Coherence.High (strand clear delta positions)
open Spot.Ordered.Screen (advance adv_stack angular slide)
open Spot.Ordered (Pair)

abbrev Loop (w : W) := _root_.Path (positions w false) (positions w false)
def leaf (w : W) (b : Bool) : Loop w :=
  ⟨⟨strand w false (row b),Coherence.High.strands _ _ _⟩,
    (Coherence.High.ends _ _ _).1,(Coherence.High.ends _ _ _).2⟩

def circuit (w : W) : ℕ → (W → Bool) → Loop w
  | 0,p => leaf w (p [])
  | n+1,p => (circuit w n (side false p)).trans (circuit w n (side true p))

theorem every (h : 8≤w.length) (n : ℕ) (p : W → Bool) (t : I) :
    clear w (circuit w n p t) := by
  induction n generalizing p t with
  | zero => exact Coherence.High.valid h false (row (p [])) _
  | succ n ih =>
    rw [circuit,_root_.Path.trans_apply]
    split <;> exact ih _ _

theorem increment (h : 8≤w.length) (n : ℕ) (p : W → Bool) :
    advance (delta w ∘ circuit w n p) (angular (B2.exp (weave n p))) := by
  induction n generalizing p with
  | zero => exact Coherence.High.rotation h false (row (p []))
  | succ n ih =>
    have a (k l : ℤ) : angular (k+l)=angular k+angular l := by simp [angular,add_mul]
    rw [circuit,weave,B2.stack,a]
    exact adv_stack _ _ _ (ih _) (ih _)

theorem project (h : 8≤w.length) (d : Diagram)
    (v : slide (clear w) (circuit w n p) (strand w false d)) :
    B2.exp d=2*(ways n p:ℤ) ∧ 2*ways n p≤d.length := by
  obtain ⟨H,c,a,r,t,z,u⟩ := v
  let F := delta w ∘ H
  have i : (fun b => F (0,b))=delta w ∘ circuit w n p := by funext y;simp [F,a]
  have j : (fun b => F (1,b))=delta w ∘ strand w false d := by funext y;simp [F,r]
  have q := Spot.Ordered.Screen.adv_fixed F ((Coherence.High.delta_c _).comp c)
    (fun x => (u x).2) (fun _ => by simp [F,t]) (fun _ => by simp [F,z])
    (show advance (fun b => F (0,b)) (angular (B2.exp (weave n p))) from i.symm ▸ increment h n p)
  rw [j] at q
  have g := Spot.Ordered.Screen.angular_inj
    (Spot.Ordered.Screen.adv_unique (Coherence.High.rotation h _ _) q)
  exact ⟨g.trans (populations _ _).2,length_bound g⟩

end
end KnotRoundTrip.Next.Turns
