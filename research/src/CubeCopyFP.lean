import CubeCopy

/-! The copy is appended uniformly to the exact input code. Both copies
retain the original cubic bound, calculated after the gate is charged. -/
namespace KnotRoundTrip.Next.Saturation.Copy
open Complexity Complexity.TM Complexity.CircuitCode CoastlineQ.Own
open Coast.Native Mask.Puncture
open scoped Classical
noncomputable section
variable {p c : W} {C : RawCircuit} {j H pad : ℕ} {M : TM j}

def produce (b : Bool) (z : W) :=
  let x := pairSnd z
  let w := width (2*(pairFst z).length+3)
  let g := Wire.digits x
  NatCode.encode (g+1) ++ x.drop (g+1) ++ (tail b (w+g-1)).encode

theorem program (b : Bool) : produce b∈FP := by
  have t := ((UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 3)
  have w := ((UnaryFn.const 7).mul t).add (UnaryFn.const 6)
  have g := Wire.count_fp pairSnd_mem_FP
  have m := g.add (UnaryFn.const 1)
  have v := (w.add g).sub (UnaryFn.const 1)
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Shore.Pick.nat_print m) (drop_mem_FP pairSnd_mem_FP m))
    (Shore.Pick.gate_print (op b) false false v v)

theorem generated (p : W) (C : RawCircuit) (b : Bool) :
    produce b (pair p C.encode)=(wrap (width (2*p.length+3)) C b).encode := by
  simp only [produce,pairFst_pair,pairSnd_pair,Wire.header]
  rw [RawCircuit.encode,RawCircuit.encode,length]
  simp only [wrap,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
  rw [List.drop_left' (show (NatCode.encode C.length).length=C.length+1 by simp [NatCode.encode])]

def twin (b : Bool) (z : W) := pair (pairFst z) (produce b z)
theorem uniform (M : TM j) (H : ℕ) (b : Bool) :
    twin b ∘ Mask.Puncture.reduce M H∈FP :=
  mem_FP_comp (Mask.Puncture.uniform M H) (mem_FP_pair pairFst_mem_FP (program b))

theorem readback (p : W) (C : RawCircuit) (b : Bool) :
    read p (produce b (pair p C.encode))=b := by
  rw [generated,read]
  have e := select (width (2*p.length+3)) C b
  rw [show _=some b from e];rfl

theorem price {w n : ℕ} {D : TMDesc} (time : w=2*n+3) (large : 131072≤n)
    (small : c.length≤n) (wide : D.w<w) (b : Bool) :
    let G := wrap (width w) (Mask.omitted D w c) b
    G.WellFormed (width w) ∧ G.encode.length≤n^3 := by
  have top := (Mask.minus_bill time (by omega) small wide).1
  have ok := wf top b
  refine ⟨ok,Wide.invoice (by omega) (show 0<101 by decide) (by omega) ?_
    (by unfold width;omega) ok⟩
  have u := CoastlineQ.Quant.Early.Words.exact_cost (Mask.start D w)
    (Nat.toBits (D.w+1) D.toTM.qhalt.val)
  rw [Nat.length_toBits] at u
  simp only [length,Mask.omitted,BoolFormula.length_compileRaw,Mask.minus,Mask.entry,
    Mask.pins,Mask.lock,Mask.fire,Mask.form,BoolFormula.size,Mask.eq_cost,Shore.Pick.length]
  omega

end
end KnotRoundTrip.Next.Saturation.Copy
