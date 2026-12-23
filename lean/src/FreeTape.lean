import TapeCuts

/-! Reserve the first m propositional variables for the free address.
Only two binary clauses per bit are required. All other variables are
shifted upward by m, including the computation-tableau auxiliaries. -/
namespace BarrierRoundTrip.TapeCuts
open Complexity Complexity.SAT
noncomputable section

def fits (a : W) (α : TotalAssignment) := ∀ j < a.length, α j = value a j

def possible (φ : CNF) (a : W) :=
  ∃ α : TotalAssignment, fits a α ∧ CNF.evalTotal α φ = true

def part (c t h m j : ℕ) : CNF :=
  let v := variableAt c t h m j
  [[Lit.pos j, Lit.pos (v+m)], [Lit.negVar j,Lit.pos (v+1+m)]]

def switches (c t h m : ℕ) : CNF :=
  (List.range m).flatMap (part c t h m)

def common (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) : CNF :=
  before N t u m ++ after N t u.length m

def free (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) : CNF :=
  (common N t u m).mapVar (·+m) ++ switches (Fintype.card N.Q) t u.length m

def skip (m : ℕ) (β : TotalAssignment) : TotalAssignment := fun i => β (i+m)

theorem eval_shift (m : ℕ) (φ : CNF) (β : TotalAssignment) :
    CNF.evalTotal β (φ.mapVar (·+m)) = CNF.evalTotal (skip m β) φ := by
  simp only [CNF.evalTotal,CNF.mapVar,List.all_map]
  apply congrArg (fun f : Clause → Bool => φ.all f)
  funext c
  simp only [Function.comp_apply,Clause.mapVar,Clause.evalTotal,List.any_map]
  rfl

private theorem part_eval (c t h : ℕ) {a : W} {β : TotalAssignment}
    (pre : fits a β) (j : ℕ) (small : j < a.length) :
    CNF.evalTotal β (part c t h a.length j) =
      Clause.evalTotal (skip a.length β) [inputLit c t h a.length j (value a j)] := by
  simp only [part,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
    List.any_nil,inputLit,Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal,pre j small]
  cases value a j <;> simp [skip]

theorem switches_eval (c t h : ℕ) {a : W} {β : TotalAssignment} (pre : fits a β) :
    CNF.evalTotal β (switches c t h a.length) =
      CNF.evalTotal (skip a.length β) (mid c t h a) := by
  simp only [CNF.evalTotal,switches,mid,List.all_flatMap,List.all_map]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  exact iff_of_eq (congrArg (fun v => v=true) (part_eval c t h pre j (List.mem_range.mp hj)))

theorem preserves (N : NTM 1) (t : ℕ) (u a : W) (β : TotalAssignment) (pre : fits a β) :
    CNF.evalTotal β (free N t u a.length) =
      CNF.evalTotal (skip a.length β) (tableauCNFFlat N t (u++a)) := by
  rw [free,Pinned.eval_append,eval_shift,switches_eval _ _ _ pre,split,common]
  simp only [Pinned.eval_append,Bool.and_assoc,Bool.and_comm]

theorem set_input (N : NTM 1) (t : ℕ) (u a : W) :
    possible (free N t u a.length) a ↔ N.AcceptsInTime (u++a) t := by
  rw [← tableauCNFFlat_satisfiable_iff,CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨β,pre,ok⟩
    exact ⟨skip a.length β,(preserves N t u a β pre).symm.trans ok⟩
  · rintro ⟨α,ok⟩
    let β : TotalAssignment := fun j =>
      if j < a.length then value a j else α (j-a.length)
    have pre : fits a β := fun _ le => ite_eq_left le
    have eq : skip a.length β = α := by
      funext j
      simp [skip,β]
    refine ⟨β,pre,?_⟩
    rw [preserves N t u a β pre,eq]
    exact ok

theorem address_fits (N : NTM 1) (t : ℕ) (u : W) (m : ℕ) : m ≤ (free N t u m).encode.length := by
  suffices ∀ js : List ℕ, js.length ≤
      (CNF.encode (js.flatMap (part (Fintype.card N.Q) t u.length m))).length by
    rw [free,CNF.encode_append,List.length_append]
    have h := this (List.range m)
    rw [List.length_range] at h
    unfold switches
    omega
  intro js
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    rw [List.length_cons,List.flatMap_cons,CNF.encode_append,List.length_append]
    have pos : 0 < (part (Fintype.card N.Q) t u.length m j).encode.length := by
      simp only [part,CNF.length_encode,List.foldr_cons,List.foldr_nil]
      omega
    omega

end
end BarrierRoundTrip.TapeCuts
#print axioms BarrierRoundTrip.TapeCuts.preserves
#print axioms BarrierRoundTrip.TapeCuts.set_input
#print axioms BarrierRoundTrip.TapeCuts.address_fits
