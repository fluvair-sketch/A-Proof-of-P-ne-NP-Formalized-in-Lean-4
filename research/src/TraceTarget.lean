import OrthCore
import ActualTrace
import ReturnTest

/-!
# Reading an orthogonal target by a separate acyclic computation

The computation uses the original gates in their actual order. No truth-table
synthesis and no call to an assumed optimal compiler are needed. All mask bits
belong to the formal comparison, not to the solver's original problem.
-/
namespace TraceTarget
open GateSelf OrthCore ProgramGraph
variable {m n : ℕ}
set_option maxRecDepth 4800
set_option maxHeartbeats 1200000

def Calculated (P : Prog m) :=
  ∃ C : Net m (4+m), C.cost = m ∧ ∀ u, C.run (data u) = P.trace u

/-- An arbitrary fixed implementation, viewed at affine input ports. -/
theorem from_net (C : Net 1 n) (ports : Fin n → Wire (4+C.cost)) :
    ∃ P : Prog C.cost, Calculated P ∧
      (∀ u, P.trace u = ActualTrace.gates C (fun i => Wire.eval (ports i) (data u))) ∧
      ∀ u, (label P).out u = C.run (fun i => Wire.eval (ports i) (data u)) 0 := by
  obtain ⟨a,b,formula⟩ := ActualTrace.readout C 0
  obtain ⟨D,cost,exported⟩ := ActualTrace.export_all C
  let g (u : Addr C.cost) := ActualTrace.gates C (fun i => Wire.eval (ports i) (data u))
  refine ⟨⟨g,Wire.subst a ports,b⟩,⟨D.rewire ports,by rw [Net.cost_rewire,cost],?_⟩,
    fun _ => rfl,?_⟩
  · intro u
    rw [Net.run_rewire,exported]
  · intro u
    simp only [label,readout,Wire.eval_subst,formula,g]

private def xport (i : Fin 2) : Wire (4+m) := Net.src (Fin.castAdd m (Fin.castAdd 2 i))
private def yport (i : Fin 2) : Wire (4+m) := Net.src (Fin.castAdd m (Fin.natAdd 2 i))
private def aport (i : Fin m) : Wire (4+m) := Net.src (Fin.natAdd 4 i)
private def exchange (m : ℕ) : Fin (4+m) → Wire (4+m) :=
  Fin.append (Fin.append yport xport) aport

@[simp] private theorem xeval (i : Fin 2) (u : Addr m) : Wire.eval (xport i) (data u) = u.1 i := by
  rw [xport,data,Net.src_eval,Fin.append_left,Fin.append_left]
@[simp] private theorem yeval (i : Fin 2) (u : Addr m) : Wire.eval (yport i) (data u) = u.2.1 i := by
  rw [yport,data,Net.src_eval,Fin.append_left,Fin.append_right]
@[simp] private theorem aeval (i : Fin m) (u : Addr m) : Wire.eval (aport i) (data u) = u.2.2 i := by
  rw [aport,data,Net.src_eval,Fin.append_right]

private theorem flip (u : Addr m) :
    (fun i => Wire.eval (exchange m i) (data u)) = data (swap u) := by
  funext i
  change Wire.eval (Fin.append (Fin.append yport xport) aport i) (data u) =
    Fin.append (Fin.append u.2.1 u.1) u.2.2 i
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.append_left,Fin.append_left]
    change Fin (2+2) at j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left,Fin.append_left,yeval]
    | right j => rw [Fin.append_right,Fin.append_right,xeval]
  | right j => rw [Fin.append_right,Fin.append_right,aeval]

/-- Accumulate the products of two lists of wires in their given order. -/
private theorem dots (c : Wire n) (a b : Fin m → Wire n) :
    ∃ C : Net 1 n, C.cost = m ∧ ∀ x, C.run x 0 =
      Wire.eval c x + ∑ i, Wire.eval (a i) x * Wire.eval (b i) x := by
  induction m generalizing n with
  | zero => exact ⟨.done (fun _ => c),rfl,fun x => by simp [Net.run]⟩
  | succ m ih =>
    have add {k : ℕ} (l r : Wire k) (x : Vec k) :
        Wire.eval (l+r) x = Wire.eval l x + Wire.eval r x := by
      simp only [Wire.eval,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    obtain ⟨C,cost,ok⟩ := ih (Wire.shift c + Net.src 0)
      (fun i => Wire.shift (a i.succ)) (fun i => Wire.shift (b i.succ))
    refine ⟨.gate (a 0) (b 0) C,by rw [Net.cost,cost],fun x => ?_⟩
    simp only [Net.run,ok,add,Wire.eval_shift,Net.src_eval,push_zero,Fin.sum_univ_succ,add_assoc]

/-- Swapped execution, one product per mask bit, and the base product.
This graph computes T_C. Its own target uses its NEW trace. -/
theorem additional {P : Prog m} (h : Calculated P) :
    ∃ D : Net 1 (4+m), D.cost = 2*m+1 ∧ ∀ u, D.run (data u) 0 = (label P).target u := by
  obtain ⟨C,cost,ok⟩ := h
  let left : Fin m → Wire (m+m) := fun i => Net.src (Fin.castAdd m i)
  let right : Fin m → Wire (m+m) := fun i => Net.src (Fin.natAdd m i)
  obtain ⟨D,fee,out⟩ := dots (Net.src (0 : Fin ((m+m)+1)))
    (fun i => Wire.shift (left i)) (fun i => Wire.shift (right i))
  let carry : Fin (m+m) → Wire ((4+m)+m) :=
    Fin.append (fun j : Fin m => Net.src (Fin.castAdd m (Fin.natAdd 4 j)))
      (fun j : Fin m => Net.src (Fin.natAdd (4+m) j))
  let K : Net m (4+m) := C.rewire (exchange m)
  let H : Net 1 (4+m) := K.chain Net.src
    (.gate (Wire.subst (xport (m:=m) 0) (fun i => Net.src (Fin.castAdd m i)))
           (Wire.subst (xport (m:=m) 1) (fun i => Net.src (Fin.castAdd m i)))
           (D.rewire (Wire.after carry)))
  refine ⟨H,?_,fun u => ?_⟩
  · simp only [H,K,Net.chain_cost,Net.cost_rewire,Net.cost,cost,fee];omega
  · have hK : K.run (data u) = P.trace (swap u) := by
      unfold K
      rw [Net.run_rewire,flip,ok]
    let t := Fin.append (data u) (P.trace (swap u))
    have hcarry : (fun j => Wire.eval (carry j) t) = Fin.append u.2.2 (P.trace (swap u)) := by
      funext j
      cases j using Fin.addCases <;>
        simp only [carry,Net.src_eval,t,data,Fin.append_left,Fin.append_right]
    simp only [H,Net.chain_eval,Net.src_eval,hK,Net.run,Wire.eval_subst,Fin.append_left,
      xeval,Net.run_rewire,Wire.after_eval,out,Wire.eval_shift,push_zero]
    change base u.1 + (∑ i, Wire.eval (left i) (fun j => Wire.eval (carry j) t) *
      Wire.eval (right i) (fun j => Wire.eval (carry j) t)) = _
    rw [hcarry]
    simp only [left,right,Net.src_eval,Fin.append_left,Fin.append_right,label,orth]
end TraceTarget
