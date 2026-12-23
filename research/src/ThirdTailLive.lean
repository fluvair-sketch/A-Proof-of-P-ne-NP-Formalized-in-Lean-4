import ThirdTail

/-! The near-end rival is a legal positive K15 board. All four
addresses have a real diagonal. Its additional clause eliminates
the switch phase but does not change the previous clause prefix. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT LivePairs SecondExchange BarrierRoundTrip
open Weave.OddCube (Corner add origin)
open scoped Classical
noncomputable section
variable {a w : Bits} {φ : CNF}

theorem extract {c : CNF} (v : ThreeSAT.Witness (pairFst (pairWord c)) w) :
    w.length≤c.encode.length+1 ∧ CNF.eval w c=true ∧ c.Is3CNF := by
  rw [pairWord,pairFst_pair] at v
  obtain ⟨⟨d,e,l,h⟩,t⟩ := v
  have eq := CNF.encode_injective e
  subst d
  exact ⟨l,h,(ThreeSAT.Syntax.encode_mem_language_iff _).mp t⟩

theorem give {c : CNF} (s : c.Is3CNF) (l : w.length≤c.encode.length+1)
    (e : CNF.eval w c=true) : ThreeSAT.Witness (pairFst (pairWord c)) w := by
  rw [pairWord,pairFst_pair]
  exact ⟨⟨_,rfl,l,e⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr s⟩

theorem tautology (l : Lit) (w : Bits) : Clause.eval w [Lit.pos 0,Lit.negVar 0,l]=true := by
  simp only [Clause.eval,List.any_cons,Lit.eval,Lit.negVar,Lit.pos]
  cases Assignment.get w 0 <;> rfl

theorem free (w : Bits) (π : CNF) (r : ℕ) : CNF.eval w (old π r)=CNF.eval w π := by
  simp only [old,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,taut,tautology,Bool.and_true]

theorem guarded (w : Bits) (π : CNF) (r : ℕ) : CNF.eval w (alt π r)=true ↔
    CNF.eval w π=true ∧ (Assignment.get w 0=true → Assignment.get w 6=true) := by
  have g : Clause.eval w guard=true ↔ (Assignment.get w 0=true → Assignment.get w 6=true) := by
    simp only [guard,Clause.eval,List.any_cons,List.any_nil,Lit.eval,Lit.negVar,Lit.pos]
    cases Assignment.get w 0 <;> cases Assignment.get w 6 <;> decide
  simp only [alt,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,taut,tautology,Bool.and_true,
    Bool.true_and,Bool.and_eq_true,g]

theorem form (f : CNF) : (alt (π0 f) (room f)).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with p|p
  · exact legal f c p
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl <;> rfl

theorem preserved (f : CNF) (len : a.length=2) : Static.valid (other f) a := by
  let u := old (π0 f) (room f)
  let v := alt (π0 f) (room f)
  have same : u.encode.length=v.encode.length :=
    (raw_size _ _).1.trans (raw_size _ _).2.symm
  have h : Static.valid (pairWord u) a := by
    rw [show pairWord u=base f from (original f).symm]
    exact (Screen.table true f len).1
  have g : Board.geometry 2 (PrefixView.root u.encode) (Static.main a) := by
    have q := h.2.1
    rw [Static.base,pairWord,pairFst_pair] at q
    exact q
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [other,pairWord,pairFst_pair,len];rfl
  · rw [Static.base,other,pairWord,pairFst_pair]
    exact (PrefixView.geometry same a).mp g
  · have q := h.2.2 i
    have witness : ThreeSAT.Witness (pairFst (pairWord u)) (Pinned.easy++a) := q.1
    obtain ⟨l,p,_⟩ := extract witness
    refine ⟨give (form f) ?_ ?_,q.2⟩
    · rw [same] at l;exact l
    · apply (guarded _ _ _).mpr
      exact ⟨(free _ _ _).symm.trans p,fun _ => rfl⟩

theorem shape (f : CNF) (hit : CNF.eval w (π0 f)=true) :
    Assignment.get w 0=true ∧ Assignment.get w 2=true ∧ Assignment.get w 4=false := by
  have p := CNF.evalTotal_to3Aux_sound_internal (Assignment.get w)
    (Pinned.counter (Screen.source true f)) (Pinned.gated (Screen.source true f)) hit
  obtain ⟨l,r,q,_⟩ := (Pinned.semantics _ _).mp p
  exact ⟨l,r,q⟩

theorem passes (f : CNF) (a : Bits) (p : Circuit.path (other f) a w) :
    Circuit.phase w=false := by
  obtain ⟨i,j,h⟩ := p
  have sat : ThreeSAT.Witness (pairFst (other f)) w := h.1
  obtain ⟨_,ok,_⟩ := extract sat
  obtain ⟨good,rule⟩ := (guarded _ _ _).mp ok
  obtain ⟨l,m,r⟩ := shape f good
  have u := rule l
  obtain ⟨tail,e⟩ := h.2
  let z := add (SecondExchange.e.symm i) (SecondExchange.e.symm j)
  change (PanelFormula.candidate z++a)++tail=w at e
  rw [←e] at l m r u ⊢
  generalize z = z' at l m r u ⊢
  rcases z' with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d <;> first | rfl | contradiction

theorem stable (f : CNF) (len : a.length=2) : Circuit.completeAt (other f) a :=
  (Circuit.cuts (preserved f len)).2.2.2.mpr fun _ => passes f a
theorem yes (f : CNF) : other f∈Circuit.closed := ⟨[false,false],stable f rfl⟩

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.preserved
#print axioms Elevator.Third.Tail.stable
#print axioms Elevator.Third.Tail.yes
