import FibreBase

/-! Saturate each source coordinate before using it to switch
one of the two extra clause bits. An endpoint already forced by
a cell never moves. -/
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

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def fit (x : ℝ) := Flags.clamp (2*x-1/2)
def literal (p : Space) (x : Lit) := if x.sign then p x.var else 1-p x.var
def grade (p : Space) (x : Lit) := Flags.clamp (4*literal p x-3)
def lift (p : Space) : Space := fun i => fit (p i)
theorem fit_c : Continuous fit :=
  Flags.clip.comp (by fun_prop : Continuous (fun x : ℝ => 2*x-1/2))
theorem grade_c (x : Lit) : Continuous (fun p => grade p x) := by
  apply Flags.clip.comp
  change Continuous (fun p : Space => 4*literal p x-3)
  unfold literal
  cases x.sign <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
theorem at_zero : fit 0=0 := Flags.start (by norm_num)
theorem at_one : fit 1=1 := Flags.stop (by norm_num)
theorem fixes {r : ℝ} (h : r=if b then 1 else 0) : fit r=r := by
  rw [h];cases b;exact at_zero;exact at_one
theorem pinned (h : on p x) : grade p x=1 := by
  have k : literal p x=1 := by
    unfold literal
    unfold on hits at h
    cases e : x.sign <;> simp [e] at h ⊢ <;> simp [h]
  rw [grade,k];apply Flags.stop;norm_num
theorem reliable (h : grade p x≠0) : on (lift p) x := by
  have e : 3<4*literal p x := lt_of_not_ge (fun w => h (Flags.start (by linarith)))
  unfold literal at e
  unfold on hits lift fit
  cases g : x.sign <;> simp only [g,Bool.false_eq_true,ite_false,ite_true] at e ⊢
  · apply Flags.start;linarith
  apply Flags.stop;linarith

def gate (φ : CNF) (p : Space) (j : ℕ) : ℝ :=
  match φ[j/2]? with
  | some [x,_,w] => if j%2=0 then 1-grade p x else grade p w
  | _ => 0
theorem gate_c (φ : CNF) (j : ℕ) : Continuous (fun p => gate φ p j) := by
  unfold gate
  split
  · split
    · exact continuous_const.sub (grade_c _)
    exact grade_c _
  exact continuous_const
theorem bound (φ : CNF) (p : Space) (j : ℕ) : Flags.unit (gate φ p j) := by
  unfold gate
  split
  · next x _ w _ =>
    split
    · have k : Flags.unit (grade p x) := Flags.bounded _
      exact ⟨sub_nonneg.mpr k.2,sub_le_self _ k.1⟩
    exact Flags.bounded _
  exact ⟨le_rfl,zero_le_one⟩

theorem pair (e : φ[i]?=some [x,y,w]) (p : Space) :
    gate φ p (2*i)=1-grade p x ∧ gate φ p (2*i+1)=grade p w := by
  simp [gate,show 2*i/2=i by omega,show (2*i+1)/2=i by omega,e,
    show (2*i+1)%2=1 by omega]

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
