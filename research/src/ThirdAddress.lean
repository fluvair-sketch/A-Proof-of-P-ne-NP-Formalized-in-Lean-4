import ThirdWideLimit

/-! The widened board is always closed at some address. Recovering
the original meaning requires controlling the full family of addresses
consistent with the pins. This test is invariant under caching. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip SecondExchange
open Weave.OddCube (add)
open scoped Classical
noncomputable section
variable {a w : Bits} {f : CNF}

theorem anchor_formula (f : CNF) (w : Bits) :
    CNF.eval w (form f 5)=CNF.eval w (Tail.π0 f) := by
  simp only [form,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Tail.taut,Tail.tautology,
    Bool.and_true]

theorem lift_word {F : CNF} {u w : Bits} (hit : CNF.eval w F=true)
    (pre : u <+: w) (size : u.length≤F.encode.length+1) :
    ∃ v : Bits, u <+: v ∧ v.length≤F.encode.length+1 ∧ CNF.eval v F=true := by
  let N := F.encode.length+1
  let v := Assignment.ofFn N (Assignment.get w)
  have len : v.length=N := Assignment.ofFn_length _ _
  refine ⟨v,?_,len.le,?_⟩
  · rw [List.prefix_iff_eq_take] at pre ⊢
    apply List.ext_getElem
    · rw [List.length_take,len,min_eq_left size]
    · intro i hi hj
      have l : i<w.length := lt_of_lt_of_le hi (List.IsPrefix.length_le
        (List.prefix_iff_eq_take.mpr pre))
      have h : Assignment.get v i=Assignment.get w i := Assignment.ofFn_get _ (hi.trans_le size)
      rw [Assignment.get,Assignment.get,List.getElem?_eq_getElem (by omega : i<v.length),
        List.getElem?_eq_getElem l,Option.getD_some,Option.getD_some] at h
      rw [List.getElem_take,h]
      have p := congrArg (fun z : Bits => z[i]?) pre
      simpa only [List.getElem?_eq_getElem hi,List.getElem?_take,hi,ite_true,
        List.getElem?_eq_getElem l,Option.some.injEq] using p
  · rw [←CNF.evalTotal_get_internal] at hit ⊢
    rw [←hit]
    apply CNF.evalTotal_eq_of_agree_internal
    intro c mem l e
    apply Assignment.ofFn_get
    exact Nat.lt_succ_of_le (((Clause.var_le_maxVar e).trans
      (CNF.clause_maxVar_le_maxVar mem)).trans (CNF.maxVar_le_encode_length _))

theorem valid_wide (f : CNF) (l : a.length=22) : Static.valid (word f 5) a :=
  (positive f).1 a (l.trans (width f 5).symm)

theorem open_at (l : a.length=22) (hit : TapeCuts.possible (Screen.source true f) a) :
    ¬Circuit.completeAt (word f 5) a := by
  have room : a.length≤(Screen.source true f).encode.length := by
    have p : 22≤(Screen.pins true).encode.length := by decide
    rw [Screen.source,CNF.encode_append,List.length_append,l]
    exact p.trans (Nat.le_add_right _ _)
  obtain ⟨u,⟨⟨ψ,eq,_,sol⟩,_⟩,pre⟩ := Static.reopened _ a room hit
  have key := CNF.encode_injective eq
  subst ψ
  have sol' : CNF.eval u (form f 5)=true := by
    rw [Static.formula,CNF.eval_append,Bool.and_eq_true] at sol
    rw [anchor_formula];exact sol.1
  have sz : (PanelFormula.candidate Pinned.switch++a).length≤(form f 5).encode.length+1 := by
    obtain ⟨d,hi,h⟩ := (geometry f a l).1 none
    change d≤(pairFst (word f 5)).length+1 at hi
    rw [word,pairFst_pair] at hi
    rw [List.length_append,PanelFormula.length_candidate,←Static.row_length Static.first a none none]
    exact (h none).2.trans_le hi
  obtain ⟨v,p,len,ok⟩ := lift_word sol' pre sz
  intro closed
  apply Tail.incompatible closed _ (show Stars.stem a <+: v from p)
  rw [word,pairFst_pair]
  refine ⟨⟨_,rfl,len,ok⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr ?_⟩
  intro c mem
  rcases List.mem_append.mp mem with h|h
  · exact Tail.legal f c h
  · rw [List.mem_singleton.mp h];rfl

theorem opposite_path (p : Circuit.path (word f 5) a w)
    (different : Circuit.phase w≠false) : TapeCuts.possible (Screen.source true f) a := by
  obtain ⟨i,j,h⟩ := p
  have witness : ThreeSAT.Witness (pairFst (word f 5)) w := h.1
  rw [word,pairFst_pair] at witness
  obtain ⟨⟨ψ,e₀,_,hit⟩,_⟩ := witness
  have eq := CNF.encode_injective e₀
  subst ψ
  rw [anchor_formula] at hit
  have t := CNF.evalTotal_to3Aux_sound_internal (Assignment.get w)
    (Pinned.counter (Screen.source true f)) (Pinned.gated (Screen.source true f)) hit
  obtain ⟨u,v,_,side⟩ := (Pinned.semantics _ _).mp t
  obtain ⟨r,ext⟩ := h.2
  let z := add (e.symm i) (e.symm j)
  change (PanelFormula.candidate z++a)++r=w at ext
  have off : Assignment.get w 6≠true := by
    intro on
    rw [←ext] at u v on different
    generalize z = x at u v on different
    rcases x with ⟨b,d,g⟩
    cases b <;> cases d <;> cases g <;> contradiction
  refine ⟨Pinned.rest (Assignment.get w),?_,side.resolve_left off⟩
  intro k lt
  rw [←ext,List.append_assoc,Pinned.rest,Assignment.get,
    List.getElem?_append_right (by rw [PanelFormula.length_candidate];omega),
    PanelFormula.length_candidate,Nat.add_sub_cancel,List.getElem?_append_left lt]
  rfl

theorem status_at (f : CNF) (l : a.length=22) :
    Circuit.completeAt (word f 5) a ↔ ¬TapeCuts.possible (Screen.source true f) a := by
  constructor
  · exact fun h p => open_at l p h
  · intro no
    apply (Circuit.cuts (valid_wide f l)).2.2.2.mpr
    exact fun _ p => Classical.byContradiction fun d => no (opposite_path p d)

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.open_at
#print axioms Elevator.Third.Wide.opposite_path
#print axioms Elevator.Third.Wide.status_at
