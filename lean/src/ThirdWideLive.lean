import ThirdWide

/-! Every 22-bit address retains the easy diagonal. At the all-true
address the pin on variable 3 rules out the switch branch. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT LivePairs SecondExchange BarrierRoundTrip
open Weave.OddCube (add)
open scoped Classical
noncomputable section

private theorem eval_form (f : CNF) (w : Bits) :
    CNF.eval w (form f 5)=CNF.eval w (Tail.π0 f) := by
  simp only [form,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Tail.taut,Tail.tautology,
    Bool.and_true]

private theorem syntax_form (f : CNF) : (form f 5).Is3CNF := by
  intro c mem
  rcases List.mem_append.mp mem with old|last
  · exact Tail.legal f c old
  · rw [List.mem_singleton.mp last];rfl

private theorem valid22 (f : CNF) (a : Bits) (len : a.length=22)
    (g : Board.geometry 2 (Static.base (word f 5)) (Static.main a)) :
    Static.valid (word f 5) a := by
  have room : a.length ≤ (Screen.source true f).encode.length := by
    have p : 22≤(Screen.pins true).encode.length := by decide
    rw [Screen.source,CNF.encode_append,List.length_append,len]
    exact p.trans (Nat.le_add_right _ _)
  refine ⟨?_,g,fun i => ?_⟩
  · rw [word,pairFst_pair,len]
  · have d := Static.always (Screen.source true f) a room i
    refine ⟨?_,d.2⟩
    change ThreeSAT.Witness (pairFst (word f 5)) (Pinned.easy++a)
    rw [word,pairFst_pair]
    refine ⟨⟨_,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (syntax_form f)⟩
    · obtain ⟨n,cap,row⟩ := g.1 i
      change n≤(pairFst (word f 5)).length+1 at cap
      rw [word,pairFst_pair] at cap
      rw [List.length_append,Pinned.easy_length,←Static.row_length Static.first a i i]
      exact (row i).2.trans_le cap
    · have old : ThreeSAT.Witness (Static.formula (Screen.source true f) a.length).encode
          (Pinned.easy++a) := d.1
      obtain ⟨⟨ψ,e,_,hit⟩,_⟩ := old
      have eq := CNF.encode_injective e
      subst ψ
      rw [Static.formula,CNF.eval_append,Bool.and_eq_true] at hit
      rw [eval_form]
      exact hit.1

private theorem phase22 (f : CNF) (w : Bits)
    (p : Circuit.path (word f 5) (List.replicate 22 true) w) :
    Circuit.phase w=false := by
  obtain ⟨i,j,h⟩ := p
  have witness : ThreeSAT.Witness (pairFst (word f 5)) w := h.1
  rw [word,pairFst_pair] at witness
  obtain ⟨⟨ψ,e,_,hit⟩,_⟩ := witness
  have eq := CNF.encode_injective e
  subst ψ
  rw [eval_form] at hit
  have truth := CNF.evalTotal_to3Aux_sound_internal (Assignment.get w)
    (Pinned.counter (Screen.source true f)) (Pinned.gated (Screen.source true f)) hit
  obtain ⟨u,v,_,side⟩ := (Pinned.semantics _ _).mp truth
  obtain ⟨t,ext⟩ := h.2
  let z := add (SecondExchange.e.symm i) (SecondExchange.e.symm j)
  change (PanelFormula.candidate z++List.replicate 22 true)++t=w at ext
  have on : Assignment.get w 6=true := by
    apply side.resolve_right
    intro sat
    have pin := ((Screen.eval _ _ _).mp sat).1.1
    rw [←ext] at pin
    exact Bool.false_ne_true pin.symm
  rw [←ext] at u v on ⊢
  generalize z = x at u v on ⊢
  rcases x with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d <;> first | rfl | contradiction

theorem live22 (f : CNF)
    (geom : ∀ a : Bits, a.length=22 →
      Board.geometry 2 (Static.base (word f 5)) (Static.main a)) :
    allAddresses (word f 5) ∧ word f 5∈Circuit.closed := by
  have valid (a : Bits) (len : a.length=22) := valid22 f a len (geom a len)
  refine ⟨fun a l => valid a (l.trans (width f 5)),List.replicate 22 true,?_⟩
  exact (Circuit.cuts (valid _ (List.length_replicate ..))).2.2.2.mpr (phase22 f)

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.live22
