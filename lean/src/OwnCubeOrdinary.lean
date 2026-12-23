import OwnCubeTickView

/-! The global positive-output guarantee can hold together with
a real cubic realization of the diagonal at every candidate. On
a negative page this does not fix the selected early failure. The
same algorithm works without a core or an archive on its input. -/
namespace CoastlineQ.Own.Cube.Ordinary
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Context
open Quant
open Pinned (GoodAt)
open Saturation.Drop (Contract)
open scoped Classical
noncomputable section

variable {ι : Type} {k l : ℕ} {A : TM k} {F : Bits → Bits} {q : Polynomial ℕ}

def Selects (F : Bits → Bits) :=
  ∀ p : Bits, (F p).length≤p.length^3 ∧ (p∈Shore.Q ↔ Bare.Valid p (F p))

def emit (F : Bits → Bits) (p c : Bits) :=
  if p∈Shore.Q then F p else c.take (p.length^3)

def read (F : Bits → Bits) (p : Bits) (i : ι) : Rule ι :=
  fun w v => if p∈Shore.Q then observes F p w else v i

theorem emit_fp (price : F∈FP) (level : Shore.Q∈Complexity.P) :
    (fun z => emit F (pairFst z) (pairSnd z))∈FP := by
  have test : FPPred (fun p => p∈Shore.Q) := exists_decisionFn_of_mem_P level
  exact (test.comp pairFst_mem_FP).ite_mem_FP (mem_FP_comp pairFst_mem_FP price)
    (take_mem_FP pairSnd_mem_FP ((UnaryFn.length pairFst_mem_FP).pow_const 3))

def inspect (F : Bits → Bits) (z : Bits) :=
  let p := pairFst (pairFst z)
  let w := pairSnd (pairFst z)
  if p∈Shore.Q then observes F p w else (pairSnd z)[0]?.getD false

theorem inspect_fp (price : F∈FP) (level : Shore.Q∈Complexity.P) :
    FPPred (fun z => inspect F z=true) := by
  have test : FPPred (fun p => p∈Shore.Q) := exists_decisionFn_of_mem_P level
  have b := test.comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have answer := (Context.reads price).comp pairFst_mem_FP
  have old := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  refine ((b.and answer).or (b.not.and old)).of_iff fun z => ?_
  simp only [inspect,Function.comp_apply]
  split <;> simp_all

theorem read_bit (F : Bits → Bits) (p w : Bits) (i : ι) (v : ι → Bool) :
    inspect F (pair (pair p w) [v i])=read F p i w v := by
  simp only [inspect,read,pairFst_pair,pairSnd_pair,List.getElem?_cons_zero,Option.getD_some]

theorem global (program : Selects F) (c : Bits) :
    Selects (fun p => emit F p c) := by
  intro p
  change (emit F p c).length≤p.length^3 ∧ (p∈Shore.Q ↔ Bare.Valid p (emit F p c))
  by_cases yes : p∈Shore.Q
  · rw [emit,ite_eq_left yes]
    exact program p
  rw [emit,ite_eq_right yes]
  exact ⟨List.length_take_le _ _,iff_of_false yes
    (fun a => yes ((Shore.original _).mpr ⟨a.1,_,a.2⟩))⟩

theorem applied (program : Selects F) (A : TM k) (l : ℕ) (i : ι)
    {C : ι → RawCircuit} (paid : Paid (Select.packet A l) (Shore.page A l).length C) :
    let p := Shore.page A l
    let P := Select.packet A l
    ∃ B : RawCircuit, emit F p (C i).encode=B.encode ∧ B.encode.length≤p.length^3 ∧
      inv P B=mix P (read F p i) C := by
  let p := Shore.page A l
  by_cases yes : p∈Shore.Q
  · have ok := (program p).2.mp yes
    obtain ⟨B,e,_⟩ := representation (F:=F) (A:=A) (l:=l) ⟨ok.1,ok.2.2⟩
    have eq : F p=B.encode := e
    refine ⟨B,(ite_eq_left yes).trans eq,(congrArg List.length eq.symm).trans_le ok.2.1,?_⟩
    funext t m a v
    exact (Context.actual eq _).symm.trans (ite_eq_left yes).symm
  exact ⟨C i,(ite_eq_right yes).trans (List.take_of_length_le (paid i).2),(paid i).2,
    by funext t m a v; exact (ite_eq_right yes).symm⟩

theorem law (program : Selects F) (A : TM k) (l : ℕ) (i : ι) :
    Reliable (Select.packet A l) (Shore.page A l).length (read F (Shore.page A l) i) := by
  intro C paid z all
  obtain ⟨B,eq,_,same⟩ := applied program A l i paid
  rw [←same,←Block.worker,←eq]
  by_cases yes : Shore.page A l∈Shore.Q
  · have valid := (program _).2.mp yes
    obtain ⟨_,con⟩ := Shore.contract
    rw [emit,ite_eq_left yes]
    by_cases size : z.length=Shore.width (Shore.page A l)
    · exact valid.2.2 _ size
    exact con.off _ _ _ valid.1 size
  rw [emit,ite_eq_right yes,List.take_of_length_le (paid i).2,Block.worker]
  exact all i

theorem faithful (program : Selects F) (contract : Contract q) (A : TM k) (l : ℕ) (i : ι)
    (D : RawCircuit) (paid : Bare.original A l D) :
    let p := Shore.page A l
    let P := Select.packet A l
    let f := read F p i
    Cheap P p.length f D ∧ SameWord p q P f D := by
  obtain ⟨B,_,cost,eq⟩ := applied program A l i (C:=fun _ => D) (fun _ => paid)
  exact ⟨⟨B,cost,eq⟩,B.encode,cost,
    congrArg Saturation.Drop.output ((Context.original A l contract B).trans
      (congrArg (Context.table (Select.packet A l)) eq))⟩

theorem exactly (program : Selects F) (contract : Contract q)
    {clock : ι → ℕ} {line : ι → Bits} {C : ι → RawCircuit} {D : RawCircuit} {r : Bits} {t : ℕ}
    (data : Ordered A l C clock line D r t) (i : ι) :
    let p := Shore.page A l
    let P := Select.packet A l
    let f := read F p i
    Reliable P p.length f ∧ Cheap P p.length f D ∧ SameWord p q P f D ∧
      ((∀ j, GoodAt P (mix P f C) (line j)) ↔ p∈Shore.Q) ∧
      (p∉Shore.Q → ∀ z, ¬GoodAt P (mix P f C) z ↔ z=line i) := by
  have valid := law program A l i
  obtain ⟨cheap,echo⟩ := faithful program contract A l i D ⟨data.formed,data.last.1⟩
  refine ⟨valid,cheap,echo,⟨fun ok => data.original contract ⟨_,valid,ok,echo⟩,?_⟩,?_⟩
  · intro yes u
    obtain ⟨B,eq,_,h⟩ := applied program A l i data.paid
    rw [←h,←Block.worker,←eq,emit,ite_eq_left yes]
    exact ((program _).2.mp yes).2.2 _ (data.one u).2.1
  intro no z
  have same : mix (Select.packet A l) (read F (Shore.page A l) i) C=inv (Select.packet A l) (C i) := by
    funext t m a v;exact ite_eq_right no
  have dom : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  rw [same,←Block.worker,(data.one i).pass dom,not_not]

end
end CoastlineQ.Own.Cube.Ordinary
#print axioms CoastlineQ.Own.Cube.Ordinary.emit_fp
#print axioms CoastlineQ.Own.Cube.Ordinary.inspect_fp
#print axioms CoastlineQ.Own.Cube.Ordinary.exactly
