import VLFirstSaving

/-!
From the shear back to literal transpositions. Subtract twice the
second calibration slice from every slice, then negate just the first
row of each active pair. This is an integral involution of the whole
tensor, preserving pure width. The error amplification is at most 3.
-/
namespace VerifierLift.Reflect
noncomputable section
open scoped Classical
open Pencil (Tri a b c)
open VerifierLift.Orbit (Sq)
variable {D H : Type}

def flip (i : Port D H) (r : ℝ) := if head i then -r else r
def across : Tensor (Port D H) Tri →+ Tensor (Port D H) Tri where
  toFun T := fun w => Matrix.of fun i j => flip i (T w i j-(T b i j + T b i j))
  map_zero' := by funext w;ext i j;simp [flip]
  map_add' := by
    intro T U;funext w;ext i j
    simp only [Matrix.of_apply,Pi.add_apply,Matrix.add_apply,flip]
    split <;> ring

theorem apply (T : Tensor (Port D H) Tri) (w i j) :
    across T w i j=flip i (T w i j-(T b i j+T b i j)) := rfl

theorem twice (T : Tensor (Port D H) Tri) : across (across T)=T := by
  funext w
  ext i j
  simp only [apply,flip]
  split <;> ring

theorem pure (x y : Port D H → ℝ) (z : Tri → ℝ) :
    across (pureT x y z)=pureT (fun i => flip i (x i)) y (fun w => z w-(z b+z b)) := by
  funext w;ext i j
  simp only [apply,pureT,Matrix.of_apply,flip]
  split <;> ring

theorem rank {T : Tensor (Port D H) Tri} {r : ℕ} (h : Width T r) : Width (across T) r := by
  obtain ⟨x,y,z,rfl⟩ := h
  rw [map_sum]
  simp_rw [pure]
  exact ⟨_,_,_,rfl⟩

theorem grid {T : Tensor (Port D H) Tri} {s t : ℝ} (h : OnGrid s t T) :
    OnGrid s t (across T) := by
  intro w i j
  have g := (h w i j).sub ((h b i j).add (h b i j))
  rw [apply,flip];split
  · exact g.neg
  · exact g

theorem bound {T : Tensor (Port D H) Tri} {e : ℝ} (h : Tiny e T) : Tiny (3*e) (across T) := by
  intro w i j
  have g := (abs_sub (T w i j) (T b i j + T b i j)).trans
    (add_le_add (h w i j) ((abs_add_le _ _).trans (add_le_add (h b i j) (h b i j))))
  rw [apply,flip]
  split
  · rw [abs_neg];exact g.trans_eq (by ring)
  · exact g.trans_eq (by ring)

variable [DecidableEq D] [DecidableEq H]

theorem values (D H : Type) [DecidableEq D] [DecidableEq H] :
    let T := across (Pencil.encode D (1 : Sq H))
    T a=1 ∧ T b=pin D H ∧ T c=swapM D H := by
  dsimp only
  have ha := (Pencil.marks (D:=D) (1 : Sq H)).1
  have hb := (Pencil.marks (D:=D) (1 : Sq H)).2.1
  have hc : Pencil.encode D (1 : Sq H) c = 1+Pencil.twist D 1 := rfl
  refine ⟨?_,?_,?_⟩
  · ext i j
    by_cases e : i=j
    · subst j;by_cases s : head i <;> norm_num [apply,flip,ha,hb,pin,s]
    · simp [apply,flip,ha,hb,pin,e]
  · ext i j
    by_cases e : i=j
    · subst j;by_cases s : head i <;> norm_num [apply,flip,hb,pin,s]
    · simp [apply,flip,hb,pin,e]
  · ext (i|⟨i,s⟩) (j|⟨j,t⟩)
    · simp [apply,flip,hc,hb,pin,swapM,Pencil.twist,Matrix.one_apply,head,exchange]
    · simp [apply,flip,hc,hb,pin,swapM,Pencil.twist,Matrix.one_apply,head,exchange]
    · simp [apply,flip,hc,hb,pin,swapM,Pencil.twist,Matrix.one_apply,head,exchange]
    · by_cases e : i=j <;> cases s <;> cases t <;>
        norm_num [apply,flip,hc,hb,pin,swapM,Pencil.twist,Matrix.one_apply,head,exchange,e]

variable [Fintype D] [Fintype H]

def test (D H : Type) [Fintype D] [Fintype H] : Test (Port D H) Tri (Rows D H) where
  read := (mapM a b c).comp across
  scale := 2
  delta := 9
  cap := fun h => rank_lift a b c (rank h)
  grid := fun h => lift_grid a b c (grid h)
  tiny := by
    intro e T pos tiny i j
    exact (lift_tiny a b c (by positivity) (bound tiny) i j).trans_eq (by ring)

theorem active (D H : Type) [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H] :
    (test D H).read (Pencil.encode D (1 : Sq H)) = 1 := by
  obtain ⟨ha,hb,hc⟩ := values D H
  exact corrected ha hb hc

end
end VerifierLift.Reflect
