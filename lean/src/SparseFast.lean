import SparseLoop

/-! A simulator in the original FP class. The table may be supplied
as a variable parameter, including when the query is adaptive.
No invocation of a SAT solver occurs. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT 
open BarrierRoundTrip.OracleCompile (Job Code)
open scoped Classical
noncomputable section
variable {r k : ℕ} {A : W → BooleanOracle} {p z : W → W} {t : W → ℕ}

def endFrame (C : Code r k) (A : W → BooleanOracle) (p z : W → W) (t : W → ℕ) (x : W) :=
  packAt (p x) (t x+2) (path C (A (p x)) (z x) (t x))

theorem long_run (C : Code r k) (h : permitted A) (u : p∈FP) (v : z∈FP)
    (g : UnaryFn t) : endFrame C A p z t∈FP := by
  let D := fun x => t x+2
  have d : UnaryFn D := g.add (UnaryFn.const 2)
  let init := fun x => packAt (p x) (D x) (OracleCfg.init C.start (z x) : Config r k)
  have pc : emits id p := ⟨_,u,fun _ => rfl⟩
  have zc : emits id z := ⟨_,v,fun _ => rfl⟩
  have dc : counts id D := ⟨_,d,fun _ => rfl⟩
  have initial : init∈FP := emits.fp id_mem_FP (pc.pair (packaged.mpr (started r C.start zc dc)))
  let width := fun x => 2*(p x).length+2+widthBound (Fintype.card (Fin k)) r (D x)
  have w : UnaryFn width := (((UnaryFn.const 2).mul (UnaryFn.length u)).add
    (UnaryFn.const 2)).add (width_bound _ _ d)
  obtain ⟨F,f,m⟩ := iteration C h
  have le (x : W) (j : ℕ) (l : j≤(rule (t x)).length) :
      (F^[j] (init x)).length ≤ (rule (width x)).length := by
    have b : j<D x := by rw [rule,List.length_replicate] at l;unfold D;omega
    unfold init
    rw [m _ _ _ _ b.le,packAt,pair_length,rule,List.length_replicate]
    exact Nat.add_le_add_left (frame_width (enough _ _ _ b)) _
  have a := iterate_mem_FP f initial (ruler:=fun x => rule (t x))
    (width:=fun x => rule (width x)) g.mem_FP w.mem_FP le
  refine mem_FP_of_eq a ?_
  intro x
  rw [rule,List.length_replicate]
  exact m _ _ _ _ (Nat.le_add_right _ _)

theorem last_cell (C : Code r k) (h : permitted A) (u : p∈FP) (v : z∈FP)
    (g : UnaryFn t) :
    FPPred (fun x => (path C (A (p x)) (z x) (t x)).output.cells 1=Γ.one) := by
  let F := endFrame C A p z t
  have a : emits F (fun x => pair (p x) (frame (t x+2) (path C (A (p x)) (z x) (t x)))) :=
    source F
  have y := packaged.mp a.right
  exact reads.final (scan y.out (counts.const F 1) Γ.one (fun _ => by omega)) (long_run C h u v g)

def duration (j : Job) (x : W) := j.coeff*(x.length+1)^j.exponent
theorem charged (j : Job) (f : z∈FP) :
    UnaryFn (fun x => duration j (z x)) :=
  (UnaryFn.const j.coeff).mul (((UnaryFn.length f).add (UnaryFn.const 1)).pow_const j.exponent)

end
end KnotRoundTrip.Next.Sparse
