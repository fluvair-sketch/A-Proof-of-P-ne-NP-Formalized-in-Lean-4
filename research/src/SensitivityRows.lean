import SensitivityInput
import RepeatSplit

/-! Every successive pair of clauses has opposite first signs.
The literal index may vary. All three variables belong to the
same repetition component, which is proved from the actual CNF. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

def direction (i : ℕ) := decide (i%2=0)
theorem located (l : i<6*n) :
    ∃ x y w, x≤2*n ∧ y≤2*n ∧ w≤2*n ∧ (input n)[i]?=some (clause (direction i) x y w) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases e : i<6*n
    · obtain ⟨x,y,w,p,q,t,h⟩ := ih e
      exact ⟨x,y,w,by omega,by omega,by omega,by
        rw [List.getElem?_append_left (by rw [order];exact e),h]⟩
    rw [List.getElem?_append_right (by rw [order];omega),order]
    rcases (show i=6*n ∨ i=6*n+1 ∨ i=6*n+2 ∨ i=6*n+3 ∨ i=6*n+4 ∨ i=6*n+5
      by omega) with g|g|g|g|g|g
    · exact ⟨2*n,2*n+1,2*n+2,by omega,by omega,by omega,
        by rw [show direction i=true from by simp [direction] <;> omega,
          show i-6*n=0 by omega];rfl⟩
    · exact ⟨2*n,2*n+1,2*n+2,by omega,by omega,by omega,
        by rw [show direction i=false from by simp [direction] <;> omega,
          show i-6*n=1 by omega];rfl⟩
    · exact ⟨2*n+1,2*n+2,2*n,by omega,by omega,by omega,
        by rw [show direction i=true from by simp [direction] <;> omega,
          show i-6*n=2 by omega];rfl⟩
    · exact ⟨2*n+1,2*n+2,2*n,by omega,by omega,by omega,
        by rw [show direction i=false from by simp [direction] <;> omega,
          show i-6*n=3 by omega];rfl⟩
    · exact ⟨2*n+2,2*n,2*n+1,by omega,by omega,by omega,
        by rw [show direction i=true from by simp [direction] <;> omega,
          show i-6*n=4 by omega];rfl⟩
    · exact ⟨2*n+2,2*n,2*n+1,by omega,by omega,by omega,
        by rw [show direction i=false from by simp [direction] <;> omega,
          show i-6*n=5 by omega];rfl⟩

def X (n i : ℕ) := Fibre.Top.addr (page n) (i+6)
def F (n i : ℕ) := Fibre.Top.aux (page n) i
def G (n i : ℕ) := Fibre.Top.addr (page n) (Fibre.base (page n)+2*i+1)
def value (n : ℕ) (u : TotalAssignment) := u (X n 0)
def need (x : Bool) (i : ℕ) := !(x == direction i)
def uniform (n : ℕ) (u : TotalAssignment) := ∀ j≤2*n, u (X n j)=value n u
def lowerWires (n : ℕ) (u : TotalAssignment) :=
  ∀ i<6*n, u (F n i)=need (value n u) i ∧ (u (F n i)=false → u (G n i)=false)
theorem gate (x s f g : Bool) :
    ((x=s ∨ f=true) ∧ (f=false ∨ x=(!s) ∨ g=true) ∧ (g=false ∨ x=(!s))) ↔
    f=(!(x == s)) ∧ (f=false → g=false) := by
  cases x <;> cases s <;> cases f <;> cases g <;> decide
theorem reason (l : uniform n u) (v : ok (page n) peak u) : lowerWires n u := by
  have t := (Fibre.Top.phase.mp v).2
  rw [Fibre.Top.task,task] at t
  intro i k
  obtain ⟨x,y,w,p,q,r,g⟩ := located k
  have h := t i _ _ _ g
  change (u (X n x)=direction i ∨ u (F n i)=true) ∧
      (u (F n i)=false ∨ u (X n y)=(!direction i) ∨ u (G n i)=true) ∧
      (u (G n i)=false ∨ u (X n w)=(!direction i)) at h
  rw [l _ p,l _ q,l _ r] at h
  exact (gate _ _ _ _).mp h
theorem accepts (l : uniform n u) (v : lowerWires n u)
    (h : Fibre.Top.held (page n) u) : ok (page n) peak u := by
  refine Fibre.Top.phase.mpr ⟨h,?_⟩
  rw [Fibre.Top.task,task]
  intro i a b c t
  have k : i<6*n := by
    rw [←order]
    exact List.getElem?_eq_some_iff.mp t |>.choose
  obtain ⟨x,y,w,p,q,r,d⟩ := located k
  rw [d] at t
  simp only [clause,Option.some.injEq,List.cons.injEq] at t
  obtain ⟨rfl,rfl,rfl,_⟩ := t
  change (u (X n x)=direction i ∨ u (F n i)=true) ∧
      (u (F n i)=false ∨ u (X n y)=(!direction i) ∨ u (G n i)=true) ∧
      (u (G n i)=false ∨ u (X n w)=(!direction i))
  rw [l _ p,l _ q,l _ r]
  exact (gate _ _ _ _).mpr (v _ k)

theorem pinned (v : ok (page n) peak u) : uniform n u := by
  obtain ⟨f,k,t,b,a⟩ := (Fibre.Top.exact.mp v).1
  have q := (Fibre.Top.exact.mp v).2
  have h : Repeat.valid (Fibre.panel (page n) u) (Fibre.base (page n))
      (Fibre.Top.task (page n)) := q
  rw [Fibre.Top.task,task] at h
  exact (joined n _).mp (Repeat.genuine h a b)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
