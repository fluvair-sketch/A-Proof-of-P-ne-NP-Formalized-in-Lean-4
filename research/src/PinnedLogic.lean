import PinnedGate

/-! The first eight variables have a fixed meaning on the guarded family.
On the marked branch a witness exists exactly when the input CNF is
satisfiable. An independent diagonal branch always has the same solution. -/
namespace BarrierRoundTrip.Pinned
open Complexity Complexity.SAT
open PNP.PrefixLanguage (Live)
open Weave.OddCube (Corner origin)
open PanelFormula (candidate)

def rest (α : TotalAssignment) : TotalAssignment := fun i => α (i+8)

private theorem renamed (α : TotalAssignment) (c : Clause) :
    Clause.evalTotal α (c.mapVar (·+8)) = Clause.evalTotal (rest α) c := by
  simp only [Clause.mapVar,Clause.evalTotal,List.any_map]
  rfl

private theorem guarded_eval (α : TotalAssignment) (c : Clause) :
    Clause.evalTotal α (translate c) = (α 6 || Clause.evalTotal (rest α) c) := by
  rw [← renamed]
  simp only [translate,guardLit,Clause.evalTotal,List.any_cons,Lit.evalTotal_pos_internal]

theorem body_eval (α : TotalAssignment) (φ : CNF) :
    CNF.evalTotal α (inner φ) = (α 6 || CNF.evalTotal (rest α) φ) := by
  induction φ with
  | nil =>
    simp only [inner,List.map_nil,List.nil_append,tail,guardLit,CNF.evalTotal,Clause.evalTotal,
      List.all_cons,List.any_cons,List.any_nil,List.all_nil,Lit.evalTotal_negVar_internal,
      Lit.evalTotal_pos_internal]
    cases α 0 <;> cases α 6 <;> rfl
  | cons c cs ih =>
    change (Clause.evalTotal α (translate c) && CNF.evalTotal α (inner cs)) =
      (α 6 || (Clause.evalTotal (rest α) c && CNF.evalTotal (rest α) cs))
    rw [guarded_eval,ih]
    cases α 6 <;> simp

theorem semantics (α : TotalAssignment) (φ : CNF) :
    CNF.evalTotal α (gated φ) = true ↔ α 0 = true ∧ α 2 = true ∧ α 4 = false ∧
      (α 6 = true ∨ CNF.evalTotal (rest α) φ = true) := by
  have head : CNF.evalTotal α units = true ↔ α 0 = true ∧ α 2 = true ∧ α 4 = false := by
    simp only [units,Lift.unitClause,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,
      List.any_cons,List.any_nil,Lit.negVar,Lit.evalTotal]
    cases α 0 <;> cases α 2 <;> cases α 4 <;> decide
  rw [gated,eval_append,body_eval,Bool.and_eq_true,head,Bool.or_eq_true]
  simp only [and_assoc]

theorem needed (φ : CNF) {p : W} (ok : Live (out φ).encode p) :
    ∃ t : W, let α := Assignment.get (p ++ t)
             α 0 = true ∧ α 2 = true ∧ α 4 = false ∧ (α 6 = true ∨ φ.Satisfiable) := by
  obtain ⟨w,⟨⟨ψ,e,_,s⟩,_⟩,t,rfl⟩ := ok
  have same := CNF.encode_injective e
  subst ψ
  have h : CNF.evalTotal (Assignment.get (p ++ t)) (out φ) = true := s
  rw [out_eval] at h
  have pre := CNF.evalTotal_to3Aux_sound_internal _ (counter φ) (gated φ) h
  obtain ⟨a,b,c,d⟩ := (semantics _ φ).mp pre
  exact ⟨t,a,b,c,d.imp_right (fun sat =>
    (CNF.satisfiable_iff_functionSatisfiable_internal φ).mpr ⟨_,sat⟩)⟩

private theorem to_list (φ : CNF) (p : W) (size : p.length=8)
    (α : TotalAssignment) (agree : ∀ i < 8, α i = Assignment.get p i)
    (sat : CNF.evalTotal α (out φ) = true) : Live (out φ).encode p := by
  let N := (out φ).encode.length+1
  have fits : 8 ≤ N := by unfold N;rw [out_length];omega
  let w := Assignment.ofFn N α
  have len : w.length = N := Assignment.ofFn_length _ _
  have pre : p <+: w := by
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · rw [List.length_take,len,size,min_eq_left fits]
    · intro i hi hj
      rw [List.getElem_take]
      have atI := agree i (hi.trans_eq size)
      rw [Assignment.get,List.getElem?_eq_getElem hi,Option.getD_some] at atI
      have read : Assignment.get w i = α i := Assignment.ofFn_get _ ((hi.trans_eq size).trans_le fits)
      rw [Assignment.get,List.getElem?_eq_getElem (by omega),Option.getD_some] at read
      exact (read.trans atI).symm
  have hit : CNF.eval w (out φ) = true := by
    rw [← CNF.evalTotal_get_internal,← sat]
    apply CNF.evalTotal_eq_of_agree_internal
    intro c m l e
    apply Assignment.ofFn_get
    exact Nat.lt_succ_of_le (((Clause.var_le_maxVar e).trans
      (CNF.clause_maxVar_le_maxVar m)).trans (CNF.maxVar_le_encode_length _))
  exact ⟨w,⟨⟨out φ,rfl,len.le,hit⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr
    (shape φ)⟩,pre⟩

theorem reopened (φ : CNF) (sat : φ.Satisfiable) :
    Live (out φ).encode (candidate switch) := by
  obtain ⟨β,hit⟩ := (CNF.satisfiable_iff_functionSatisfiable_internal φ).mp sat
  let α := fun i => if i < 8 then Assignment.get (candidate switch) i else β (i-8)
  have same : rest α = β := by
    funext i
    simp [rest,α]
  have pre : CNF.evalTotal α (gated φ) = true :=
    (semantics α φ).mpr ⟨rfl,rfl,rfl,Or.inr (by rw [same];exact hit)⟩
  obtain ⟨γ,agree,yes⟩ := CNF.exists_evalTotal_to3Aux_internal _ _ α (fresh φ) pre
  apply to_list φ _ rfl γ
  · intro i small
    rw [agree i (small.trans_le (counter_ge φ))]
    exact ite_eq_left small
  · rw [out_eval];exact yes

end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.needed
#print axioms BarrierRoundTrip.Pinned.reopened
