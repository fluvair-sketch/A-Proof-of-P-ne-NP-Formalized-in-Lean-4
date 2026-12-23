import OffsetSlice

/-! Erasing one arbitrary unpinned coordinate cannot destroy or
create a homotopy type. The continuous lift may mix two possible
ends of an edge, but only where both ends really are feasible.
The bounded width and the corner condition are essential. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}

variable {P : Pins} {a b : ℝ} {v : TotalAssignment}

def set (j : ℕ) (p : Space) (a : ℝ) : Space := Function.update p j a
def erase (j : ℕ) (p : Space) := set j p (1/2)
def image (φ : CNF) (P : Pins) (j : ℕ) := erase j '' slice φ P

@[simp] theorem here (j : ℕ) (p : Space) (a : ℝ) : set j p a j=a :=
  Function.update_self _ _ _
theorem there (e : i≠j) (p : Space) (a : ℝ) : set j p a i=p i :=
  Function.update_of_ne e _ _
theorem again (j : ℕ) (p : Space) (a b : ℝ) : set j (set j p b) a=set j p a := by
  funext i;by_cases e : i=j
  · subst i;rw [here,here]
  rw [there e,there e,there e]
theorem c_set {X : Type*} [TopologicalSpace X] (j : ℕ) {p : X → Space} {a : X → ℝ}
    (c : Continuous p) (t : Continuous a) : Continuous (fun x => set j (p x) (a x)) := by
  apply continuous_pi;intro i
  by_cases e : i=j
  · subst i;simp only [here];exact t
  simp only [there e];exact (continuous_apply i).comp c
theorem c_erase (j : ℕ) : Continuous (erase j) := c_set j continuous_id continuous_const
theorem c_score (φ : CNF) (P : Pins) : Continuous (score φ P) :=
  (c_risk _).comp (c_sample _)

theorem put_unit (j : ℕ) (u : unit p) (e : Flags.unit a) : unit (set j p a) := by
  intro i;by_cases t : i=j
  · subst i;rw [here];exact e
  rw [there t];exact u i
theorem put_keeps (u : obey P p) (e : ¬P.pinned j) (a : ℝ) : obey P (set j p a) := by
  intro i t
  have k : i≠j := fun g => e (g ▸ t)
  rw [there k];exact u i t
theorem put_width (h : p∈cube φ) (b : j<Chambers.width φ) (a : ℝ) :
    supported φ (set j p a) := by
  intro i e
  rw [there (by omega : i≠j)];exact Chambers.Geo.finite_support h _ e
theorem endpoint (u : p∈slice φ P) (e : ¬P.pinned j) (m : Flags.unit a)
    (l : p j=0 → a=0) (h : p j=1 → a=1) : set j p a∈slice φ P := by
  refine ⟨face u.1 (put_unit j u.1.1 m) ?_,put_keeps u.2 e a⟩
  intro i;by_cases t : i=j
  · subst i;rw [here];exact ⟨l,h⟩
  rw [there t];exact ⟨id,id⟩

def choose (φ : CNF) (P : Pins) (j : ℕ) (p : Space) :=
  clamp (1/2+2*(score φ P (set j p 0)-score φ P (set j p 1)))
def lift (φ : CNF) (P : Pins) (j : ℕ) (p : Space) := set j (round P p) (choose φ P j p)
theorem c_choose (φ : CNF) (P : Pins) (j : ℕ) : Continuous (choose φ P j) := by
  exact Flags.clip.comp (continuous_const.add (continuous_const.mul
    (((c_score φ P).comp (c_set j continuous_id continuous_const)).sub
     ((c_score φ P).comp (c_set j continuous_id continuous_const)))))
theorem c_lift (φ : CNF) (P : Pins) (j : ℕ) : Continuous (lift φ P j) :=
  c_set j (c_round P) (c_choose _ _ _)
theorem valid_end (u : p∈slice φ P) (e : ¬P.pinned j) :
    score φ P (set j p 0)≤0 ∨ score φ P (set j p 1)≤0 := by
  by_cases h : p j=1
  · exact .inr (zero (endpoint u e ⟨zero_le_one,le_rfl⟩
      (fun k => (zero_ne_one (k.symm.trans h)).elim) (fun _ => rfl)))
  exact .inl (zero (endpoint u e ⟨le_rfl,zero_le_one⟩ (fun _ => rfl) (fun k => (h k).elim)))

theorem eligible (u : p∈slice φ P) (e : ¬P.pinned j) (b : j<Chambers.width φ)
    (t : corner (lift φ P j (erase j p)) v) :
    let a : ℝ := if v j then 1 else 0
    round P (set j p a)∈slice φ P := by
  have k := valid_end u e
  have f := t j
  simp only [lift,here,choose,erase,again] at f
  apply valid
  · exact put_unit _ u.1.1 (by split <;> simp [Flags.unit])
  · exact put_width u.1 b _
  · exact put_keeps u.2 e _
  split
  · rename_i a
    by_contra! s
    have m := k.resolve_right (by linarith)
    have q := f.1 (Flags.start (by linarith))
    rw [a] at q;contradiction
  rename_i a
  by_contra! s
  have m := k.resolve_left (by linarith)
  exact a (f.2 (Flags.stop (by linarith)))

theorem legal_lift (u : p∈slice φ P) (e : ¬P.pinned j) (b : j<Chambers.width φ) :
    lift φ P j (erase j p)∈slice φ P := by
  have k := put_keeps u.2 e (1/2)
  have v : unit (erase j p) := put_unit _ u.1.1 (by norm_num [Flags.unit])
  refine ⟨⟨put_unit _ (rounded v k) (Flags.bounded _),fun a h => ?_⟩,
    put_keeps (maintains _ _) e _⟩
  apply (eligible u e b h).1.2 a
  intro i
  by_cases r : i=j
  · subst i
    rw [round,ite_eq_right e,snap,here]
    cases t : a j <;> norm_num [move,clamp]
  have f := h i
  simp only [lift,there r,round,snap,erase] at f ⊢
  exact f
end
end KnotRoundTrip.Next.Offset
