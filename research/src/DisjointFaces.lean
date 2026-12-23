import DisjointBits

/-! Each step that updates a set of independent wires is a
whole legal cube with the same readable tag. Hence every binary
test constant along edges is constant across the step. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

def label (n : ℕ) (a : TotalAssignment) (i : ℕ) :=
  read (forward i) (a (X n (src i))) (a (X n (dst i))) (wires n a i)
def tagged (n : ℕ) (ρ : Data) (a : TotalAssignment) := ∀ i<3*n, label n a i=ρ i
def unused (n i : ℕ) := i≠B n ∧ ¬(X n 0 ≤ i ∧ i≤X n (2*n)) ∧
  ¬(F n 0 ≤ i ∧ i<F n 0+12*n)
def fixed (n : ℕ) (v : TotalAssignment) := ∀ i, unused n i → v i=sourceState n false i
theorem literal : fixed n (state n b a₀ W) := by
  rintro i ⟨p,q,r⟩
  simp only [state,ite_eq_right q,ite_eq_right r,sourceState,Function.update_of_ne p]
def region (n : ℕ) (ρ : Data) (a : TotalAssignment) := valid n true a ∧ tagged n ρ a ∧ fixed n a
def holds (n : ℕ) (ρ : Data) (a : Data) (W : Table) :=
  ∀ i<3*n, good (forward i) (ρ i) (a (src i)) (a (dst i)) (W i)=true
def sameBox (n : ℕ) (ρ : Data) (a : Data) (W Z : Table) :=
  ∀ i<3*n, box (forward i) (ρ i) (a (src i)) (a (dst i)) (W i) (Z i)
def mix (a u v : TotalAssignment) := ∀ i, a i=u i ∨ a i=v i
def hold (n : ℕ) (ρ : Data) (f : TotalAssignment → Bool) :=
  edge (size (page n)) (region n ρ) f

theorem enters (f : fixed n u) (k : header n u) (v : u (B n)=false)
    (g : ∀ i<3*n, good (forward i) (ρ i) (u (X n (src i))) (u (X n (dst i))) (wires n u i)=true) :
    region n ρ u := by
  have a : admissible n u := fun i h => ((Bool.and_eq_true _ _).mp (g i h)).1
  obtain ⟨q,w,s,t⟩ := k
  refine ⟨Fibre.state.mpr ⟨q,w,?_,off a v⟩,(fun i h =>
    beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (g i h)).2),f⟩
  exact ⟨by simp [Gate.address,peak],fun _ => t,fun _ => s,
    fun h => (Bool.false_ne_true h.symm).elim⟩

theorem access (e : 0<n) (h : holds n ρ a₀ W) :
    region n ρ (state n false a₀ W) := by
  refine enters literal (physical e) (ctl e _ _ _) (fun i l => ?_)
  rw [word e l,hit (sites l).1,hit (sites l).2.1]
  exact h i l

theorem force_header (p : header n u)
    (k : ∀ j<X n 0, a j=u j) : header n a := by
  obtain ⟨r,w,q,h⟩ := p
  have v (i) (l : i≤8) : Single.data (page n) a i=Single.data (page n) u i :=
    k (i+1+N n) (by rw [xloc];omega)
  refine ⟨Overall.transfer r (fun i l => k _ ?_),
    ⟨(k (N n) (by rw [xloc];omega)).trans w.1,?_⟩,
    (v 2 (by decide)).trans q,(v 6 (by decide)).trans h⟩
  · change i<N n at l;rw [xloc];omega
  rw [Gate.marks,v 7 (by decide),v 8 (by decide),v 3 (by decide),
    v 0 (by decide),v 1 (by decide),v 4 (by decide)]
  exact w.2

theorem equal (m : mix a u v) (j : ℕ) (h : u j=v j) : a j=u j :=
  (m j).elim id (fun t => t.trans h.symm)
theorem options (m : mix a u v) (j : ℕ) : either (u j) (v j) (a j)=true := by
  simp only [either,Bool.or_eq_true,beq_iff_eq]
  exact m j

theorem across (e : 0<n) (h : hold n ρ f) (g : sameBox n ρ a₀ W Z) :
    f (state n false a₀ W)=f (state n false a₀ Z) := by
  apply Sensitivity.mix h
  intro a m
  have t (i) (l : i<X n 0) : a i=state n false a₀ W i :=
    equal m _ (by rw [old e l,old e l])
  have d (i) (l : i≤2*n) : a (X n i)=a₀ i :=
    (equal m _ (by rw [hit l,hit l])).trans (hit l)
  have p : fixed n a := by
    intro i q
    exact (m i).elim (fun g => g.trans (literal i q)) (fun g => g.trans (literal i q))
  refine enters p (force_header (physical e) t)
    ((t (B n) (by rw [xloc,B];omega)).trans (ctl e _ _ _)) ?_
  intro i l
  have s : can (wires n (state n false a₀ W) i) (wires n (state n false a₀ Z) i)
      (wires n a i)=true := by
    simp only [can,wires,options m]
    rfl
  rw [word e l,word e l] at s
  rw [d _ (sites l).1,d _ (sites l).2.1]
  exact g i l _ s

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
