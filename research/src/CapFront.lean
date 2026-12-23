import CapStamp

/-! Set Z to its common cap value, lower Y and X, leave S fixed,
then raise the marker. Every intermediate vertex is legal. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

def front (z : W) (n : ℕ) := {i | N z ≤ i ∧ i<n+N z ∧ i≠3+N z}
def goal (d : Bool) (z : W) : TotalAssignment :=
  fun i => if i=N z then d else decide (i=4+N z)
def pin (d : Bool) (z : W) (n : ℕ) := paint (front z n) (goal d z)
theorem free (h : i<N z) : i∉front z n := fun v => h.not_ge v.1
theorem fixed (z : W) (n : ℕ) : 3+N z∉front z n := fun v => v.2.2 rfl
theorem past (h : n≤5) (p : 5+N z ≤ i) : i∉front z n :=
  fun v => by have := v.2.1;omega
theorem unseen (z : W) (n : ℕ) (i) (t : i∈front z n) : N z ≤ i ∧ i≠3+N z := ⟨t.1,t.2.2⟩

theorem lowering (t : i=1+N z ∨ i=2+N z)
    (v : stamp (front z n) (goal d z) a i=true) : a i=true := by
  rw [stamp] at v;split at v
  · rw [goal,ite_eq_right (by omega : i≠N z),decide_eq_false (by omega : i≠4+N z)] at v
    contradiction
  exact v

theorem raise_pin (h : vertex (form d z) a) (l : n≤5) :
    vertex (form d z) (stamp (front z n) (goal d z) a) := by
  by_cases e : n=0
  · have f : stamp (front z n) (goal d z) a=a := by
      funext i
      exact ite_eq_right (fun t => by obtain ⟨u,v,_⟩ := t;omega)
    rwa [f]
  let b := stamp (front z n) (goal d z) a
  obtain ⟨p,t,g⟩ := (meaning _ _ _).mp h.2
  have o : b (3+N z)=a (3+N z) := ite_eq_right (fixed _ _)
  have r : b (N z)=d := (ite_eq_left
    (show N z∈front z n from ⟨le_rfl,by omega,by omega⟩)).trans
      (show goal d z (N z)=d from ite_eq_left rfl)
  have k (i) (m : 5+N z ≤ i) : b i=a i := ite_eq_right (past l m)
  refine ⟨fun i m => (k i (by rw [bound] at m;have := Fold.room z;omega)).trans (h.1 i m),
    (meaning _ _ _).mpr ⟨transfer p (fun _ q => ite_eq_right (free q)),?_,?_⟩⟩
  · refine ⟨fun _ => (Fold.first z b).trans r,fun v => o.trans
      (t.2.1 (lowering (z:=z) (n:=n) (d:=d) (a:=a) (.inl rfl) v)),?_,?_⟩
    · rcases t.2.2.1 with f|f
      · exact .inl (o.trans f)
      right
      change b (4+N z)=true
      rw [show b=stamp (front z n) (goal d z) a from rfl,stamp]
      split
      · simp [goal]
      exact f
    refine Expand.control z (fun v => o.trans v) ?_ (fun i v => (k _ (by omega : 5+N z ≤ i+N z)).symm)
      t.2.2.2
    intro w
    exact Bool.eq_false_iff.mpr fun y => Bool.false_ne_true
      (w.symm.trans (lowering (z:=z) (n:=n) (d:=d) (a:=a) (.inr rfl) y))
  intro x s i q
  have f := lowering (z:=z) (n:=n) (d:=d) (a:=a) (.inr rfl) x
  exact (ite_eq_right (free q)).trans (g f (o.symm.trans s) i q)

theorem pin_in (h : p∈region d z A) (l : n≤5) : pin d z n p∈region d z A :=
  ⟨paints h.1 (fun _ t => raise_pin t l),by rw [pin,retained (unseen _ _)];exact h.2⟩
theorem untouched (z : W) (d : Bool) (p : Space) : pin d z 0 p=p := by
  funext i
  exact ite_eq_right (fun t => by obtain ⟨u,v,_⟩ := t;omega)
theorem front_done (z : W) (d : Bool) (p : Space) :
    pin d z 5 p (N z)=draw (goal d z) (N z) ∧
    pin d z 5 p (1+N z)=0 ∧ pin d z 5 p (2+N z)=0 ∧ pin d z 5 p (4+N z)=1 := by
  simp only [pin,paint,front,Set.mem_setOf_eq,goal,draw]
  split_ifs <;> simp_all <;> omega
end
end KnotRoundTrip.Next.Overall.Cap
