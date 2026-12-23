import ThirdTerminal

/-! The *same* canonical family has two quite different lifetimes.
On an unsatisfiable source the body already rules out every switch.
This is uniform over all regular completions of the same length. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {f ψ : CNF} {y a w : Bits}

def body (f : CNF) := doubleBits (π0 f).encode

theorem first_part (f : CNF) : body f <+: base f := by
  rw [original,old,pairWord,CNF.encode_append]
  simp only [body,pair,delimit,doubleBits,List.flatMap_append,List.append_assoc]
  exact List.prefix_append _ _

theorem parse_body (sy : ψ.Is3CNF) (len : (pairWord ψ).length=(base f).length)
    (h : agrees (base f) (pairWord ψ) ((body f).length+1)) :
    ∃ τ : CNF, ψ=π0 f++τ := by
  obtain ⟨u,e⟩ := first_part f
  obtain ⟨z,eq⟩ := prefix_word (p:=body f) (u:=u) e.symm len h
  obtain ⟨r,rw1,_⟩ := PrefixParse.peel (x:=(π0 f).encode) (y:=ψ.encode)
    (w:=[true,true]) (z:=z) eq
  obtain ⟨τ,et,_⟩ := PrefixParse.formula (legal f) sy rw1.symm
  exact ⟨τ,et⟩

theorem regular_syntax (v : Static.valid y a) (len : a.length=2) :
    ∃ ψ : CNF, y=pairWord ψ ∧ ψ.Is3CNF := by
  have r : ThreeSAT.Witness (pairFst y) (Pinned.easy++a) := (v.2.2 none).1
  obtain ⟨⟨τ,e,_,_⟩,sy⟩ := r
  refine ⟨τ,?_,(ThreeSAT.Syntax.encode_mem_language_iff _).mp ?_⟩
  · have b := v.1
    rw [e,len] at b
    exact b.symm
  · rwa [←e]

theorem pull_path (len : y.length=(base f).length)
    (h : agrees (base f) y ((body f).length+1)) (v : Static.valid y a) (l : a.length=2)
    (p : Circuit.path y a w) : Circuit.path (base f) a w := by
  obtain ⟨ψ,rfl,sy⟩ := regular_syntax v l
  obtain ⟨τ,rfl⟩ := parse_body sy len h
  obtain ⟨i,j,q⟩ := p
  have e : ThreeSAT.Witness (pairFst (pairWord (π0 f++τ))) w := q.1
  obtain ⟨bound,value,_⟩ := extract e
  rw [CNF.eval_append,Bool.and_eq_true] at value
  rw [original] at len ⊢
  refine ⟨i,j,give ?_ ?_ ?_,q.2⟩
  · intro c mem
    rcases List.mem_append.mp mem with u|u
    · exact legal f c u
    · rw [List.mem_singleton.mp u];rfl
  · rw [pairWord,pairWord,pair_length,pair_length] at len
    omega
  · rw [free];exact value.1

theorem settled (no : ¬f.Satisfiable) (good : regular y) (len : y.length=(base f).length)
    (h : agrees (base f) y ((body f).length+1)) :
    ∀ a : Bits, a.length=2 → Circuit.completeAt y a := by
  intro key l
  obtain ⟨v,_,closed,_⟩ := Screen.table true f l
  apply (Circuit.cuts (good.2 key l)).2.2.2.mpr
  intro z p
  exact (Circuit.cuts v).2.2.2.mp (closed.mpr fun t => no t.2) z
    (pull_path len h (good.2 key l) l p)

theorem early (no : ¬f.Satisfiable) :
    Depth.depth regular Circuit.closed (base f) ≤ (body f).length := by
  have ex : Depth.resolved regular Circuit.closed (base f) (body f).length := by
    rintro y ⟨good,len,diff⟩ h
    exact diff (iff_of_true ((Screen.language _ _).mpr (fun t => no t.2))
      ⟨_,settled no good len h [false,false] rfl⟩)
  exact Nat.find_min' _ ex

theorem size_gap (f : CNF) :
    2*(body f).length+160≤(base f).length ∧ (base f).length=cut f+63 := by
  refine ⟨?_,(bounds f).1⟩
  let m := (π0 f).encode.length
  have big := Nat.lt_size_self (Static.target m 2)
  have even := Lift.encode_even (π0 f)
  have p : m+64≤2*Static.pad m 2 := by
    rw [Static.pad,Nat.pow_succ]
    unfold Static.target at *
    omega
  rw [body,doubleBits_length,base,Screen.board,Static.pack,pair_length,Static.formula_length]
  change 2*(2*m)+160 ≤ 2*(m+(14+2*Static.pad m 2))+2+(List.replicate 2 true).length
  rw [List.length_replicate]
  omega

theorem dichotomy (f : CNF) :
    let d := Depth.depth regular Circuit.closed (base f)
    let N := (base f).length
    (f.Satisfiable ↔ d=N-63) ∧ (¬f.Satisfiable ↔ 2*d+160≤N) ∧
    (N/2<d ↔ f.Satisfiable) := by
  intro d N
  have ⟨s,l⟩ := size_gap f
  change 2*(body f).length+160 ≤ N at s
  by_cases sat : f.Satisfiable
  · have e : d=N-63 := exact_size sat
    exact ⟨iff_of_true sat e,iff_of_false (not_not.mpr sat) (by omega),iff_of_true (by omega) sat⟩
  · have e : d≤(body f).length := early sat
    exact ⟨iff_of_false sat (by omega),iff_of_true sat (by omega),iff_of_false (by omega) sat⟩

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.pull_path
#print axioms Elevator.Third.Tail.early
#print axioms Elevator.Third.Tail.dichotomy
