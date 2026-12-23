import ThirdContext
import ThirdDepth

/-! The four-board promise is material. A fifth legal board already
has the same length and both of the observed bits, yet requires the
opposite answer from the anchor. It belongs to the original Screen
family and is fixed before a program or read order is chosen. -/
namespace Elevator.Third
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def extraFormula : CNF := [[Lit.pos 0],[Lit.pos 0],[Lit.negVar 0]]
def extra := Screen.board true extraFormula

theorem impossible : ¬extraFormula.Satisfiable := by
  rintro ⟨w,h⟩
  simp only [extraFormula,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,
    Lit.eval,Lit.pos,Lit.negVar] at h
  cases p : Assignment.get w 0 <;> simp [p] at h

theorem extra_yes : extra∈Circuit.closed := by
  rw [extra,Screen.language];exact fun v => impossible v.2

theorem extra_valid (a : Bits) (len : a.length=2) :
    Static.valid extra a ∧ Circuit.completeAt extra a :=
  ⟨(Screen.table _ _ len).1,(Screen.table _ _ len).2.2.1.mpr fun e => impossible e.2⟩

def startTwo : CNF :=
  [[Lit.pos 6,Lit.pos 14,Lit.pos 14],[Lit.pos 6,Lit.pos 14,Lit.pos 14]]
def endGuard : CNF := [[Lit.pos 6,Lit.pos 0,Lit.negVar 0]]
def negative : Clause := [Lit.pos 6,Lit.negVar 14,Lit.negVar 14]

theorem blocks : Screen.rest extraFormula = startTwo ++ (negative::endGuard) := by
  have eq : Screen.rear extraFormula =
      [[Lit.pos 6,Lit.pos 14],[Lit.pos 6,Lit.pos 14],[Lit.pos 6,Lit.negVar 14],
       [Lit.pos 6,Lit.pos 0,Lit.negVar 0]] := rfl
  rw [Screen.rest,eq]
  simp only [CNF.to3Aux,Clause.to3CNF,List.nil_append,List.cons_append];rfl

theorem section_length :
    startTwo.encode.length=164 ∧ (Screen.rest extraFormula).encode.length=272 := by
  rw [blocks]
  simp only [startTwo,negative,endGuard,List.cons_append,List.nil_append,CNF.length_encode,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar]
  decide

theorem extra_word :
    extra=pair (CNF.encode (Screen.front true ++
      (startTwo ++ ((negative::endGuard)++Static.finish 2 650)))) [true,true] := by
  rw [extra,Screen.board,Static.pack,Screen.fixed,Screen.tail,front_length,section_length.2,
    blocks,List.append_assoc startTwo]
  rfl

theorem extra_length : extra.length=4008 := by
  have last : (Static.finish 2 650).encode.length=1352 := by
    simp only [Static.finish,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
      Lit.encodeRaw_length,Lit.pos,Lit.negVar]
    decide
  rw [extra,Screen.board,Static.pack,Screen.fixed,Screen.tail,front_length,section_length.2,
    pair_length,CNF.encode_append,CNF.encode_append,List.length_append,List.length_append,
    front_length,section_length.2,last]
  rfl

def commonPart := doubleBits ((Screen.front true).encode ++
  (startTwo.encode++Clause.encode [Lit.pos 6]))
theorem part_length : commonPart.length=1116 := by
  rw [commonPart,doubleBits_length,List.length_append,List.length_append,front_length,section_length.1]
  simp only [Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos]

theorem decomposition (l h : Lit) (φ : CNF) :
    ∃ v : Bits, pair (CNF.encode (Screen.front true ++
      (startTwo ++ ([Lit.pos 6,l,h]::φ)))) [true,true]=commonPart++(l.sign::v) := by
  let rest := l.sign::((List.replicate (2*l.var) true++[false,true])++
    (Clause.encode [h]++([true,false]++φ.encode)))
  have eq : CNF.encode ([Lit.pos 6,l,h]::φ) = Clause.encode [Lit.pos 6] ++ (l.sign::rest) := by
    simp only [CNF.encode_cons,Clause.encode_cons',Clause.encode_nil,List.append_assoc,
      List.append_nil,rest,List.cons_append,List.nil_append]
  refine ⟨l.sign::pair rest [true,true],?_⟩
  rw [CNF.encode_append,CNF.encode_append,eq]
  simp only [pair,delimit,commonPart,doubleBits,List.flatMap_append,List.append_assoc]
  rfl

theorem edge :
    agrees anchor extra 1117 ∧ tape anchor 1117=Γ.one ∧ tape extra 1117=Γ.zero := by
  obtain ⟨u,p⟩ := decomposition (Lit.pos 0) (Lit.negVar 0) (Static.finish 2 568)
  obtain ⟨v,q⟩ := decomposition (Lit.negVar 14) (Lit.negVar 14) (endGuard++Static.finish 2 650)
  have a : anchor=commonPart++(true::u) := by rw [anchor,printed];exact p
  have b : extra=commonPart++(false::v) := by rw [extra_word];exact q
  exact ⟨common a b (by rw [part_length]),letter a (by rw [part_length]),letter b (by rw [part_length])⟩

theorem survives {n k : ℕ} {M : TM n} (arr : arrival M anchor 953 k) :
    ¬defended M k ∧ joint M anchor extra k ∧ extra∈Circuit.closed ∧
      extra.length=anchor.length ∧ anchor∉Circuit.closed := by
  refine ⟨eliminated arr,?_,extra_yes,extra_length.trans (length true true).symm,three.1⟩
  rw [just_after,(old_cross _ _ arr).2]
  exact fun i l => edge.1 i (by omega)

theorem scanner_wrong : extra∉control ∧ extra∈Circuit.closed := by
  have a : Reader.data extra 633=true := by
    rw [Reader.data,extra,bit633,tag]
  have b : Reader.data extra 953=true := by
    have eq := edge.1 953 (by decide)
    rw [Reader.data,←eq,anchor,bit953,tag]
  exact ⟨by simp [control,Reader.task,Reader.answer,a,b],extra_yes⟩

end
end Elevator.Third
#print axioms Elevator.Third.edge
#print axioms Elevator.Third.survives
#print axioms Elevator.Third.scanner_wrong
