import LeafClause

/-! In the same physical position put two nested alternatives.
One tests A, the other tests A and B. The two CNF instances of
A and B do not share variables. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

theorem product (u v : W) (d : Bool) :
    (together u v d).Satisfiable ↔ u∈SAT.language ∧ (d=true ∨ v∈SAT.language) := by
  rw [←Elevator.Screen.holds,←local_iff,CNF.satisfiable_iff_functionSatisfiable_internal,
    CNF.satisfiable_iff_functionSatisfiable_internal,CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨a,p⟩
    rw [together,left,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift] at p
    exact ⟨⟨_,p.1⟩,⟨_,p.2⟩⟩
  rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
  let f : TotalAssignment := fun i => if i<shift v then b i else a (i-shift v)
  have e : TapeCuts.skip (shift v) f=a := by funext i;simp [TapeCuts.skip,f]
  refine ⟨f,?_⟩
  rw [together,left,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,e]
  refine ⟨p,Eq.trans ?_ q⟩
  apply CNF.evalTotal_eq_of_agree_internal
  intro c h t m
  have u := ((Clause.var_le_maxVar m).trans (CNF.clause_maxVar_le_maxVar h)).trans
    (CNF.maxVar_le_encode_length _)
  exact ite_eq_left (u.trans_lt (gap _ _))

theorem meanings (u v : W) (d : Bool) :
    phase (exhibit u v d) ↔ u∈SAT.language ∧ (d=true ∨ v∈SAT.language) := by
  rw [exhibit,actual_phase,←packed,CNFSAT.encode_mem_language_iff,product]
theorem hinge (M : TM k) (u v : W) :
    pivotal M Row.legal (exhibit u v false) (stop (exhibit u v false)) ↔
      u∈SAT.language ∧ v∉SAT.language := by
  have h : stop (exhibit u v false)=place (stem u v).length := by
    rw [stop,stride,exhibit,count_at,Nat.add_sub_cancel]
  rw [h,exhibit,public_change,←actual_phase,←actual_phase]
  change phase (exhibit u v true) ∧ ¬phase (exhibit u v false) ↔ _
  rw [meanings,meanings];simp;tauto

theorem guard_fp : (fun z => (guard z).encode)∈FP :=
  mem_FP_comp Overall.fixed_fp Expand.core_fp
theorem attached_fp : (fun z => (attached z).encode)∈FP := by
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP guard_fp (constFn_mem_FP clauseSet.encode)) ?_
  intro z;rw [attached,CNF.encode_append]
theorem shift_fp : UnaryFn shift := by
  have f : (fun z => (switch z false).encode)∈FP := by
    refine mem_FP_of_eq (Cobham.appendFn_mem_FP attached_fp
      (constFn_mem_FP (CNF.encode [Row.endC false]))) ?_
    intro z;rw [switch,CNF.encode_append]
  exact (UnaryFn.length f).add (UnaryFn.const 1)
variable {f g : W → W}
theorem stem_fp (a : f∈FP) (b : g∈FP) : (fun z => stem (f z) (g z))∈FP := by
  have k := CodeWindows.shift_fp (shift_fp.comp b) (mem_FP_comp a ThreeSAT.reduction_mem_FP)
  have p := Cobham.appendFn_mem_FP (mem_FP_comp b attached_fp)
    (constFn_mem_FP [false,false,false,true,false,false,false,true])
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP k p) fun z => ?_
  simp only [Function.comp_apply,stem,left,Elevator.Screen.encode,CodeWindows.shift_formula]
theorem exhibit_fp (d : Bool) (a : f∈FP) (b : g∈FP) :
    (fun z => exhibit (f z) (g z) d)∈FP := by
  have p := mem_FP_comp (stem_fp a b) (board_fp d)
  exact p
theorem root_fp (d : Bool) (a : f∈FP) (b : g∈FP) :
    (fun z => raw (stem (f z) (g z)) d)∈FP := by
  have p := mem_FP_comp (stem_fp a b) (raw_fp d)
  exact p
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
