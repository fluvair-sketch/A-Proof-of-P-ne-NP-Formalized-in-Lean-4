import ThirdGeometry
import ThirdWideParse
import ThirdDomain

/-! Exact cutoff on all public inputs at the fixed length. No width
assumption and no restriction to the built-in examples. On a positive
anchor a malformed final bit matters for the total language only. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip SecondExchange
open Weave.OddCube (add)
open scoped Classical
noncomputable section
variable {f : CNF} {y : Bits}

def raw (_ : Bits) := True

theorem admitted {y : Bits} (h : allAddresses y) : anyAddress y :=
  ⟨List.replicate (pairSnd y).length true,h _ (List.length_replicate ..)⟩

theorem usual (y : Bits) : anyAddress y ↔ y∈Circuit.localPair := by
  constructor
  · exact fun ⟨a,p⟩ => ⟨a,(Circuit.cuts p).1⟩
  · exact fun ⟨a,p⟩ => ⟨a,p.1⟩

theorem original_legal (f : CNF) : allAddresses (Tail.base f) := by
  obtain ⟨w,v⟩ := Tail.base_regular f
  exact fun _ l => v _ (l.trans w)

theorem before_legal (sat : f.Satisfiable) : allAddresses (Tail.earlierBoard f) := by
  obtain ⟨w,v⟩ := (Tail.before_rival sat).1
  exact fun _ l => v _ (l.trans w)

theorem clock (f : CNF) :
    Tail.cut f+32=port f ∧ (Tail.base f).length=port f+31 ∧ 728<port f := by
  have e := (Tail.bounds f).1
  have b := Tail.beyond f
  rw [port];omega

theorem other_length (f : CNF) : (word f 5).length=(Tail.base f).length :=
  length f ((by decide : 5≤13).trans (pad_room f))

theorem after_port (sat : f.Satisfiable)
    (len : y.length=(Tail.base f).length) (p : agrees (Tail.base f) y (port f+1)) :
    y∉Circuit.closed := by
  intro ok
  obtain ⟨k,h,rfl⟩ := remaining ok len p
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · rw [original] at ok
    exact Tail.closed_no sat ok
  · obtain ⟨a,v⟩ := ok
    exact illegal f pos h ⟨a,v.1⟩

theorem depth_of_sat (sat : f.Satisfiable) {U : Bits → Prop} (mem : U (word f 5)) :
    Depth.depth U Circuit.closed (Tail.base f)=port f := by
  have hi : Depth.resolved U Circuit.closed (Tail.base f) (port f) := by
    rintro y ⟨_,l,d⟩ a
    exact d (iff_of_false (Tail.closed_no sat) (after_port sat l a))
  have lo : port f-1 < Depth.depth U Circuit.closed (Tail.base f) := by
    have big := (clock f).2.2
    rw [←Depth.criterion,show port f-1+1=port f by omega]
    exact ⟨word f 5,⟨mem,other_length f,fun e =>
      Tail.closed_no sat (e.mpr (positive f).2)⟩,(edge f).1⟩
  exact le_antisymm (Nat.find_min' _ hi) (by omega)

theorem raw_depth (f : CNF) :
    Depth.depth raw Circuit.closed (Tail.base f)=
      if f.Satisfiable then port f else (Tail.base f).length := by
  split
  · next yes => exact depth_of_sat yes trivial
  · next no =>
    have h := Domain.malformed f
    have low := (Tail.size_gap f).1
    refine le_antisymm (Depth.size _ _ _) ?_
    have g : (Tail.base f).length-1<Depth.depth raw Circuit.closed (Tail.base f) := by
      rw [←Depth.criterion,show (Tail.base f).length-1+1=(Tail.base f).length by omega]
      exact ⟨_,⟨trivial,h.2.1,fun e => h.2.2.2.2
        (e.mp ((Screen.language _ _).mpr fun v => no v.2))⟩,h.2.2.1⟩
    omega

theorem no_switch (no : ¬f.Satisfiable) (valid : anyAddress y)
    (len : y.length=(Tail.base f).length)
    (h : agrees (Tail.base f) y ((Tail.body f).length+1)) : y∈Circuit.closed := by
  obtain ⟨a,v⟩ := valid
  obtain ⟨u,k⟩ := Tail.first_part f
  obtain ⟨z,j⟩ := Tail.prefix_word (p:=Tail.body f) (u:=u) k.symm len h
  refine ⟨a,(Circuit.cuts v).2.2.2.mpr ?_⟩
  intro w p
  obtain ⟨i,j',t⟩ := p
  have wit : ThreeSAT.Witness (pairFst y) w := t.1
  obtain ⟨⟨ψ,eq,_,hit⟩,sy⟩ := wit
  rw [eq] at sy
  have code := v.1
  rw [eq,←j] at code
  obtain ⟨τ,rfl,_⟩ := PrefixParse.cut (Tail.legal f)
    ((ThreeSAT.Syntax.encode_mem_language_iff _).mp sy) code.symm
  rw [CNF.eval_append,Bool.and_eq_true] at hit
  have sense := CNF.evalTotal_to3Aux_sound_internal (Assignment.get w)
    (Pinned.counter (Screen.source true f)) (Pinned.gated (Screen.source true f)) hit.1
  obtain ⟨one,two,_,side⟩ := (Pinned.semantics _ _).mp sense
  have on : Assignment.get w 6=true := by
    apply side.resolve_right
    intro both
    exact no ((CNF.satisfiable_iff_functionSatisfiable_internal _).mpr
      ⟨_,((Screen.eval _ _ _).mp both).2⟩)
  obtain ⟨r,ext⟩ := t.2
  let c := add (e.symm i) (e.symm j')
  change (PanelFormula.candidate c++a)++r=w at ext
  rw [←ext] at one two on ⊢
  generalize c = x at one two on ⊢
  rcases x with ⟨b,d,g⟩
  cases b <;> cases d <;> cases g <;> first | rfl | contradiction

theorem depth_of_not (no : ¬f.Satisfiable) {U : Bits → Prop}
    (sub : ∀ y, U y → anyAddress y) :
    Depth.depth U Circuit.closed (Tail.base f)≤(Tail.body f).length := by
  have resolved : Depth.resolved U Circuit.closed (Tail.base f) (Tail.body f).length := by
    rintro y ⟨v,l,d⟩ h
    exact d (iff_of_true ((Screen.language _ _).mpr fun t => no t.2)
      (no_switch no (sub y v) l h))
  exact Nat.find_min' _ resolved

theorem dichotomy (f : CNF) {U : Bits → Prop} (mem : U (word f 5))
    (sub : ∀ y, U y → anyAddress y) :
    let d := Depth.depth U Circuit.closed (Tail.base f)
    let N := (Tail.base f).length
    (f.Satisfiable ↔ d=N-31) ∧ (¬f.Satisfiable ↔ 2*d+160≤N) ∧
    (N/2<d ↔ f.Satisfiable) := by
  intro d N
  have s : 2*(Tail.body f).length+160≤N := (Tail.size_gap f).1
  by_cases sat : f.Satisfiable
  · have e : d=N-31 := depth_of_sat sat mem
    exact ⟨iff_of_true sat e,iff_of_false (not_not.mpr sat) (by omega),iff_of_true (by omega) sat⟩
  · have e : d≤(Tail.body f).length := depth_of_not sat sub
    exact ⟨iff_of_false sat (by omega),iff_of_true sat (by omega),iff_of_false (by omega) sat⟩

theorem example_4008 :
    Depth.depth raw Circuit.closed anchor=3977 ∧
    Depth.depth anyAddress Circuit.closed anchor=3977 ∧
    Depth.depth allAddresses Circuit.closed anchor=3977 ∧
    Depth.depth Tail.regular Circuit.closed anchor=3945 := by
  have sat := (Paper.Panel.sat true).mpr rfl
  have e : port (sample true)=3977 := by change anchor.length-31=3977;rw [anchor,Third.length]
  exact ⟨(depth_of_sat sat trivial).trans e,
    (depth_of_sat sat (admitted (positive _).1)).trans e,
    (depth_of_sat sat (positive _).1).trans e,Tail.actual_example⟩

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.raw_depth
#print axioms Elevator.Third.Wide.no_switch
#print axioms Elevator.Third.Wide.dichotomy
#print axioms Elevator.Third.Wide.example_4008
