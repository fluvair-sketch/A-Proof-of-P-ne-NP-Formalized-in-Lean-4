import ThirdArrival
import PaperFresh

/-! Four physical instances already in the Screen format. Both flags
are in one and the same word from the outset. No new compression is
applied during a run. The second flag is a syntactic feature of a very
small control family, not an oracle for satisfiability. -/
namespace Elevator.Third
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
abbrev sample := Paper.Panel.sample
def Y (b s : Bool) := Screen.board b (sample s)
def truth (b s : Bool) := !(b && s)

theorem legal (b s : Bool) :
    (Y b s ∈ Circuit.closed ↔ truth b s=true) ∧
    ∀ a : Bits, a.length=2 → Static.valid (Y b s) a ∧
      (Circuit.twoSides (Y b s) a ↔ b=true ∧ s=true) ∧
      (Circuit.completeAt (Y b s) a ↔ truth b s=true) := by
  have sat : (sample s).Satisfiable ↔ s=true := Paper.Panel.sat s
  have bit : ¬(b=true ∧ s=true) ↔ truth b s=true := by cases b <;> cases s <;> decide
  constructor
  · rw [Y,Screen.language,sat,bit]
  · intro a len
    obtain ⟨v,d,h,_⟩ := Screen.table b (sample s) len
    rw [sat] at d h
    exact ⟨v,d,h.trans bit⟩

theorem common {x y p u v : Bits} {m : ℕ}
    (e : x=p++u) (f : y=p++v) (size : p.length+1=m) : agrees x y m := by
  intro i lt
  cases i with
  | zero => rfl
  | succ i =>
    have hi : i<p.length := by omega
    rw [e,f,tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,
      List.getElem?_map,List.getElem?_map,List.getElem?_append_left hi,List.getElem?_append_left hi]

theorem letter {x p u : Bits} {b : Bool} {m : ℕ}
    (e : x=p++(b::u)) (size : p.length+1=m) : tape x m=Γ.ofBool b := by
  rw [e,←size,tape,Tape.init_cells_succ,List.getElem?_map,
    List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem pre633 (b c : Bool) (φ ψ : CNF) :
    agrees (Screen.board b φ) (Screen.board c ψ) 633 :=
  common (Screen.block b φ) (Screen.block c ψ) (by rw [Screen.size.1])

theorem bit633 (b : Bool) (φ : CNF) : tape (Screen.board b φ) 633=Γ.ofBool b := by
  have p : Screen.sign b=b::b::b::b::[] := rfl
  have e := Screen.block b φ
  rw [p,List.cons_append] at e
  exact letter e (by rw [Screen.size.1])

def data (s : Bool) : CNF :=
  [[Lit.pos 6,Lit.pos 14,Lit.pos 14],[Lit.pos 6,⟨s,14⟩,⟨s,14⟩],
    [Lit.pos 6,Lit.pos 0,Lit.negVar 0]]

theorem data_length (s : Bool) : (data s).encode.length=190 := by
  simp only [data,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar]

theorem front_length (b : Bool) : (Screen.front b).encode.length=378 := by
  simp only [Screen.front,Pinned.units,Lift.unitClause,List.cons_append,List.nil_append,CNF.length_encode,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar]

theorem reduced (s : Bool) : Screen.rest (sample s) = data s := by
  have h : Screen.rear (sample s) =
      [[Lit.pos 6,Lit.pos 14],[Lit.pos 6,⟨s,14⟩],[Lit.pos 6,Lit.pos 0,Lit.negVar 0]] := rfl
  rw [Screen.rest,h]
  simp only [CNF.to3Aux,Clause.to3CNF,List.nil_append,List.cons_append]
  rfl

def foot := [[Lit.pos 6,Lit.pos 0,Lit.negVar 0]] ++ Static.finish 2 568

theorem printed (b s : Bool) :
    Y b s = pair (CNF.encode (Screen.front b ++ (data s ++ Static.finish 2 568))) [true,true] := by
  rw [Y,Screen.board,Static.pack,Screen.fixed,Screen.tail,reduced,front_length,data_length]
  rfl

theorem length (b s : Bool) : (Y b s).length=4008 := by
  have last : (Static.finish 2 568).encode.length=1434 := by
    simp only [Static.finish,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
      Lit.encodeRaw_length,Lit.pos,Lit.negVar]
    decide
  rw [printed,pair_length,CNF.encode_append,CNF.encode_append,
    List.length_append,List.length_append,front_length,data_length,last];rfl

def marker (b : Bool) := doubleBits ((Screen.front b).encode ++
  (CNF.encode [[Lit.pos 6,Lit.pos 14,Lit.pos 14]] ++ Clause.encode [Lit.pos 6]))
theorem start_length (b : Bool) : (marker b).length=952 := by
  rw [marker,doubleBits_length,List.length_append,front_length]
  simp only [CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,List.length_append,
    Lit.encodeRaw_length,Lit.pos]

theorem section953 (b s : Bool) : ∃ r : Bits, Y b s=marker b++(s::r) := by
  let tail := (List.replicate 28 true++[false,true])++
      ([s,s]++(List.replicate 28 true++[false,true])++[true,false])
  refine ⟨s::(s::s::(doubleBits tail++pair (CNF.encode foot) [true,true])),?_⟩
  have body : CNF.encode (data s++Static.finish 2 568) =
      (CNF.encode [[Lit.pos 6,Lit.pos 14,Lit.pos 14]] ++ Clause.encode [Lit.pos 6]) ++
        ([s,s]++(tail++CNF.encode foot)) := by
    change CNF.encode ([Lit.pos 6,Lit.pos 14,Lit.pos 14]::[Lit.pos 6,⟨s,14⟩,⟨s,14⟩]::foot)=_
    simp only [CNF.encode_cons,CNF.encode_nil,Clause.encode_cons',Clause.encode_nil,tail,
      List.append_assoc,List.append_nil]
  rw [printed,CNF.encode_append,body]
  simp only [marker,pair,delimit,doubleBits,List.flatMap_append,List.append_assoc]
  rfl

theorem pre953 (b s t : Bool) : agrees (Y b s) (Y b t) 953 := by
  obtain ⟨_,h⟩ := section953 b s
  obtain ⟨_,f⟩ := section953 b t
  exact common h f (by rw [start_length])

theorem bit953 (b s : Bool) : tape (Y b s) 953=Γ.ofBool s := by
  obtain ⟨_,e⟩ := section953 b s
  exact letter e (by rw [start_length])

end
end Elevator.Third
#print axioms Elevator.Third.legal
#print axioms Elevator.Third.length
#print axioms Elevator.Third.pre953
#print axioms Elevator.Third.bit953
