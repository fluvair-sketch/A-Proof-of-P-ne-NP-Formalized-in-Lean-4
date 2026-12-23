import PinnedLogic

/-! The same eight-bit diagonal certificate works for all inputs.
On the nominated panel, one more live corner per row appears exactly
when the original SAT instance is a yes instance. -/
namespace BarrierRoundTrip.Pinned
open Complexity Complexity.SAT
open PNP.PrefixLanguage (Live)
open Weave.OddCube (Corner origin)
open PanelFormula (candidate)

private theorem always (φ : CNF) (three : φ.Is3CNF) (j : ℕ) (high : 8 ≤ j) :
    CNF.evalTotal (Assignment.get easy) (CNF.to3Aux j (inner φ)).1 = true := by
  induction φ generalizing j with
  | nil =>
    simp only [inner,List.map_nil,List.nil_append,tail,CNF.to3Aux,Clause.to3CNF,
      List.append_nil]
    rfl
  | cons c cs ih =>
    have shape : c.length = 3 := three _ List.mem_cons_self
    have rest : CNF.Is3CNF cs := fun d hd => three d (List.mem_cons_of_mem _ hd)
    change CNF.evalTotal _ (CNF.to3Aux j (translate c :: inner cs)).1 = _
    rw [CNF.to3Aux]
    dsimp only
    rw [eval_append,Bool.and_eq_true]
    refine ⟨?_,ih rest _ (by omega)⟩
    obtain _|⟨a,c⟩ := c
    · simp at shape
    obtain _|⟨b,c⟩ := c
    · simp at shape
    obtain _|⟨d,c⟩ := c
    · simp at shape
    have nil : c = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at shape;omega)
    subst c
    have aux : Assignment.get easy j = false :=
      Assignment.get_of_length_le (easy_length.trans_le high)
    have on : Assignment.get easy 6 = true := rfl
    simp only [translate,Clause.mapVar,List.map_cons,List.map_nil,Clause.to3CNF,guardLit,
      CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
      Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal,on,aux]
    rfl

private theorem simplify_units (j : ℕ) (ψ : CNF) :
    CNF.evalTotal (Assignment.get easy) (CNF.to3Aux j (units ++ ψ)).1 =
    CNF.evalTotal (Assignment.get easy) (CNF.to3Aux j ψ).1 := by
  simp only [units,Lift.unitClause,List.cons_append,List.nil_append,CNF.to3Aux,
    Clause.to3CNF,List.nil_append]
  rfl

theorem constant_ok (φ : CNF) (h : φ.Is3CNF) : ThreeSAT.Witness (out φ).encode easy := by
  refine ⟨⟨out φ,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (shape φ)⟩
  · rw [easy_length,out_length];omega
  · rw [← CNF.evalTotal_get_internal,out_eval,exact3,gated,simplify_units]
    exact always φ h _ (counter_ge _)

theorem live_main (φ : CNF) (h : φ.Is3CNF) (x : Corner) :
    Live (out φ).encode (candidate x) ↔ x = origin ∨ x=switch ∧ φ.Satisfiable := by
  constructor
  · intro hit
    obtain ⟨t,c0,c2,_,c6⟩ := needed φ hit
    rcases x with ⟨a,b,c⟩
    cases a
    · cases b
      · cases c
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl,c6.resolve_left (fun impossible => Bool.false_ne_true impossible)⟩
      · exact (Bool.false_ne_true c2).elim
    · exact (Bool.false_ne_true c0).elim
  · rintro (rfl|⟨rfl,sat⟩)
    · exact ⟨easy,constant_ok φ h,List.prefix_rfl⟩
    · exact reopened φ sat

theorem live_alt (φ : CNF) (h : φ.Is3CNF) (x : Corner) :
    Live (out φ).encode (alternate x) ↔ x = origin := by
  constructor
  · intro hit
    obtain ⟨t,c0,c2,c4,_⟩ := needed φ hit
    rcases x with ⟨a,b,c⟩
    cases a
    · cases b
      · cases c
        · rfl
        · exact (Bool.false_ne_true c4.symm).elim
      · exact (Bool.false_ne_true c2).elim
    · exact (Bool.false_ne_true c0).elim
  · rintro rfl
    exact ⟨easy,constant_ok φ h,List.prefix_rfl⟩

end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.constant_ok
#print axioms BarrierRoundTrip.Pinned.live_main
#print axioms BarrierRoundTrip.Pinned.live_alt
