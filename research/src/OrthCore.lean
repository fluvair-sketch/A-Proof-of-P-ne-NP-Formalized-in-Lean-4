import ProgramGraph
import CircuitCore

/-!
# The orthogonal program graph: the exact self-reading obstruction

The negative result is stronger than absence of loops. It rules out ANY
fixed affine readout of the proposed target from the program's own wires.
The four offending tests never use x=y. No causal assumption about the
trace is needed in this direction; actual ordered circuits are a special case.
-/
namespace OrthCore
open GateSelf ProgramGraph
abbrev Word := Vec 2
abbrev Addr (m : ℕ) := Word × Word × Vec m
variable {m : ℕ}

def swap (u : Addr m) : Addr m := (u.2.1,u.1,u.2.2)
def base (x : Word) := x 0 * x 1
def data (u : Addr m) : Vec (4+m) := Fin.append (Fin.append u.1 u.2.1) u.2.2

structure Prog (m : ℕ) where
  trace : Addr m → Vec m
  low : Wire (4+m)
  alpha : Vec m

def readout (g : Addr m → Vec m) (a : Wire (4+m)) (b : Vec m) (u : Addr m) : F :=
  Wire.eval a (data u) + ∑ j, b j * g u j

def orth (g : Addr m → Vec m) (u : Addr m) : F :=
  base u.1 + ∑ j, u.2.2 j * g (swap u) j

def label (C : Prog m) : Label (Addr m) F :=
  ⟨readout C.trace C.low C.alpha, orth C.trace⟩

def Free (C : Prog m) (f : Addr m → F) : Prop :=
  ∃ (a : Wire (4+m)) (b : Vec m), ∀ u, readout C.trace a b u = f u

/-- Four distinct ordered pairs. The test mask is fixed only AFTER the
proposed affine coefficients b are known. -/
def row (b : Vec m) (i : Fin 4) : Addr m :=
  (![(![0,0], ![0,1], b), (![0,1], ![0,0], b),
     (![1,0], ![1,1], b), (![1,1], ![1,0], b)] : Fin 4 → Addr m) i

theorem distinct (b : Vec m) (i : Fin 4) : (row b i).1 ≠ (row b i).2.1 := by
  intro he
  have h := congrFun he 1
  fin_cases i
  · exact (zero_ne_one : (0:F) ≠ 1) h
  · exact (one_ne_zero : (1:F) ≠ 0) h
  · exact (zero_ne_one : (0:F) ≠ 1) h
  · exact (one_ne_zero : (1:F) ≠ 0) h

private theorem four_affine (a : Wire (4+m)) (b : Vec m) :
    (∑ i : Fin 4, Wire.eval a (data (row b i))) = 0 := by
  unfold Wire.eval
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum]
  suffices h : (∑ i : Fin 4, push 1 (data (row b i)) j) = 0 by rw [h,mul_zero]
  rw [Fin.sum_univ_four]
  cases j using Fin.cases with
  | zero => exact (by decide : (1:F) + 1 + 1 + 1 = 0)
  | succ j =>
    simp only [push_succ,data]
    cases j using Fin.addCases with
    | left k =>
      simp only [Fin.append_left]
      fin_cases k <;> first | exact (by decide : (0:F)+0+1+1=0) | exact (by decide : (0:F)+1+0+1=0) | exact (by decide : (1:F)+0+1+0=0)
    | right k =>
      simp only [Fin.append_right]
      exact (by decide : ∀ x:F,x+x+x+x=0) (b k)

private theorem swap_cancels (g : Addr m → Vec m) (b : Vec m) :
    (∑ i : Fin 4, (∑ j, b j * g (row b i) j)) =
      ∑ i : Fin 4, (∑ j, (row b i).2.2 j * g (swap (row b i)) j) := by
  let f (i : Fin 4) := ∑ j, b j * g (row b i) j
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  change f 0+f 1+f 2+f 3 = f 1+f 0+f 3+f 2
  rw [add_comm (f 0) (f 1),add_right_comm _ (f 2) (f 3)]

/-- An odd XOR of actual errors for every choice of output coefficients. -/
theorem odd_errors (g : Addr m → Vec m) (a : Wire (4+m)) (b : Vec m) :
    (∑ i : Fin 4, (orth g (row b i) - readout g a b (row b i))) = 1 := by
  have one : (∑ i : Fin 4, base (row b i).1) = 1 := by
    rw [Fin.sum_univ_four]
    exact (by decide : (0:F)*0 + 0*1 + 1*0 + 1*1 = 1)
  simp only [orth,readout,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [four_affine,zero_add,one,swap_cancels,add_sub_cancel_right]

theorem mismatch (g : Addr m → Vec m) (a : Wire (4+m)) (b : Vec m) :
    ∃ i : Fin 4, readout g a b (row b i) ≠ orth g (row b i) := by
  by_contra no
  have he (i : Fin 4) : readout g a b (row b i) = orth g (row b i) :=
    Classical.byContradiction fun h => no ⟨i,h⟩
  have h := odd_errors g a b
  simp only [he,sub_self,Finset.sum_const_zero] at h
  exact zero_ne_one h

theorem not_free (C : Prog m) : ¬ Free C (label C).target := by
  rintro ⟨a,b,h⟩
  obtain ⟨i,hi⟩ := mismatch C.trace a b
  exact hi (h _)

theorem no_loop (C : Prog m) : ¬ Arrow (label C) (label C) := by
  intro h
  exact not_free C ⟨C.low,C.alpha,fun u => congrFun h u⟩

/-- Any arrow crosses out of the source's affine readout space. -/
theorem new_read {C D : Prog m} (e : Arrow (label C) (label D)) :
    ¬ Free C (label D).out := by
  change (label D).out = (label C).target at e
  rw [e];exact not_free C
end OrthCore
