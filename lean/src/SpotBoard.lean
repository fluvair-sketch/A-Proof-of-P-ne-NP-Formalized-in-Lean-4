import CubeBase

/-! Localize the second chamber over exactly one point of the
*existing* elevator solution space. The new clauses are explicit.
No source instance, decision bit, supplied model or oracle is read. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex trim zero)
open NameSwap (pivot body off)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def data (z : W) := col false z
def cut (z : W) := off (data z)
def n (z : W) := width (expand z)
def main (s : Bool) (z : W) := body s z (data z)
def cap (z : W) (i : ℕ) : Clause :=
  [Lit.negVar 2,Lit.negVar (i+cut z),Lit.negVar (i+cut z)]
def extra (z : W) : CNF := (List.range (n z)).map (cap z)
def form (s : Bool) (z : W) := main s z ++ extra z
def emit (s : Bool) (z : W) := (form s z).encode
def project (z : W) (a : TotalAssignment) := trim (n z) (skip (cut z) a)
def write (z : W) (b : TotalAssignment) : TotalAssignment :=
  fun i => if i<cut z then false else b (i-cut z)

theorem spacer (z : W) : 3≤cut z := by unfold cut off;omega

theorem shape (s : Bool) (z : W) : (form s z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with p|p
  · exact NameSwap.typed z _ s c p
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp p
  rfl

theorem cost_index : UnaryFn cut :=
  (UnaryFn.length (mem_FP_comp (col_fp false) Guard.word_fp)).add (UnaryFn.const 3)
theorem cost_width : UnaryFn n :=
  (UnaryFn.length right_fast).add (UnaryFn.const 1)

theorem cap_fp : (fun z =>
    CNF.encode [cap (pairFst z) (pairSnd z).length])∈FP := by
  have r := UnaryFn.index.add cost_index.lift
  have f : FPPred (fun _ : W => false=true) := FPPred.const _
  have e : (fun _ : W => Clause.encode [])∈FP := constFn_mem_FP _
  have t := write_lit (UnaryFn.const 2) f (write_lit r f (write_lit r f e))
  have t' : (fun z => Clause.encode (cap (pairFst z) (pairSnd z).length))∈FP := t
  have u := Cobham.appendFn_mem_FP t' (constFn_mem_FP [true,false])
  exact Cobham.appendFn_mem_FP u (constFn_mem_FP [])

theorem extra_fp : (fun z => (extra z).encode)∈FP := by
  refine mem_FP_of_eq (flatMap_range_mem_FP cap_fp cost_width.mem_FP) ?_
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,extra]
  generalize List.range (n z) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    exact (CNF.encode_append [cap z i] _).symm

theorem fast (s : Bool) : emit s∈FP := by
  have a := NameSwap.generate s
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP a extra_fp)
    (fun z => (CNF.encode_append (main s z) (extra z)).symm)

theorem visible (z : W) (a : TotalAssignment) (i : ℕ) (h : i<n z) :
    project z a i=a (i+cut z) := ite_eq_left h

theorem test (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (extra z)=true ↔ (a 2=true → project z a=zero) := by
  have e (i) : Clause.evalTotal a (cap z i)=true ↔
      (a 2=true → a (i+cut z)=false) := by
    simp only [cap,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal_negVar_internal]
    cases a 2 <;> cases a (i+cut z) <;> decide
  simp only [extra,CNF.evalTotal,List.all_map,List.all_eq_true,Function.comp_apply,
    List.mem_range,e]
  constructor
  · intro p on
    funext i
    by_cases t : i<n z
    · rw [visible z a i t];exact p i t on
    exact ite_eq_right t
  intro p i h v
  exact (visible z a i h).symm.trans (congrFun (p v) i)

theorem semantics (s : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (form s z)=true ↔
    CNF.evalTotal a (main s z)=true ∧ (a 2=true → project z a=zero) := by
  rw [form,Pinned.eval_append,Bool.and_eq_true,test]

theorem section_eq (s : Bool) (z : W) (b : TotalAssignment) :
    write z b=NameSwap.glue s (data z) zero b := by
  funext i
  have h := spacer z
  unfold NameSwap.glue
  change (if i<cut z then false else b (i-cut z)) =
    if i=0 then _ else if i=1 then _ else if i<cut z then zero (i-2) else b (i-cut z)
  by_cases u : i=0
  · subst i;simp [show 0<cut z by omega,zero]
  by_cases v : i=1
  · subst i;simp [show 1<cut z by omega,zero]
  simp [u,v,zero]

theorem crossed (s : Bool) (z : W) (b : TotalAssignment) :
    CNF.evalTotal (write z b) (form s z)=true ↔ CNF.evalTotal b (expand z)=true := by
  have t : write z b 2=false := ite_eq_left (spacer _)
  rw [semantics,t,and_iff_left (fun e => (Bool.false_ne_true e).elim),main,section_eq s,
    NameSwap.join,and_iff_right (show CNF.evalTotal zero (pivot (data z))=true from
      (NameSwap.pivot_spec _).2.2)]

theorem answer (s : Bool) (z : W) : emit s z∈ThreeSAT.language ↔ asks z := by
  rw [emit,ThreeSAT.encode_mem_language_iff,and_iff_right (shape s z),
    CNF.satisfiable_iff_functionSatisfiable_internal,NameSwap.yes]
  constructor
  · rintro ⟨a,p⟩
    exact ⟨_,((NameSwap.evaluated _ _ _ _).mp ((semantics _ _ _).mp p).1).2.2⟩
  exact fun ⟨b,t⟩ => ⟨_,(crossed s z b).mpr t⟩

end
end KnotRoundTrip.Next.Spot
