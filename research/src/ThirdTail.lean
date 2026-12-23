import ThirdDepth
import PrefixBoard
import PrefixParse

/-! The tail calculation is about the original static word format.
A 26-bit three-literal clause can be placed in a second legal input
while reducing the unary index of its last tautology by 13. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def pairWord (π : CNF) : Bits := pair π.encode [true,true]
def taut (q : ℕ) : Clause := [Lit.pos 0,Lit.negVar 0,Lit.pos q]
def guard : Clause := [Lit.negVar 0,Lit.negVar 0,Lit.pos 6]
def old (π : CNF) (r : ℕ) := π++[taut (r+13)]
def alt (π : CNF) (r : ℕ) := π++[taut r,guard]
def tag (q : ℕ) : Bits := Clause.encode [Lit.pos 0,Lit.negVar 0] ++
  ([true,true]++List.replicate (2*q) true)
def segment (π : CNF) (r : ℕ) := doubleBits (π.encode++tag r)
def cursor (π : CNF) (r : ℕ) := (segment π r).length+1

theorem spell (r : ℕ) (τ : CNF) : CNF.encode (taut r::τ) =
    tag r ++ (false::true::true::false::τ.encode) := by
  simp only [CNF.encode_cons,taut,tag,Clause.encode_cons',Lit.pos,Lit.negVar,
    Clause.encode_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem longer (r : ℕ) : tag (r+13) = tag r ++ List.replicate 26 true := by
  rw [tag,tag,show 2*(r+13)=2*r+26 by omega,List.replicate_add,List.append_assoc,List.append_assoc]

theorem tag_length (r : ℕ) : (tag r).length=10+2*r := by
  simp only [tag,Clause.length_encode,Lit.encodeRaw_length,List.foldr_cons,List.foldr_nil,
    Lit.pos,Lit.negVar,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

theorem raw_size (π : CNF) (r : ℕ) :
    (old π r).encode.length=π.encode.length+40+2*r ∧
    (alt π r).encode.length=π.encode.length+40+2*r := by
  have g : (CNF.encode [guard]).length=26 := by
    simp only [guard,CNF.length_encode,Clause.length_encode,Lit.encodeRaw_length,List.foldr_cons,
      List.foldr_nil,Lit.negVar,Lit.pos]
  simp only [old,alt,CNF.encode_append,spell,List.length_append,tag_length,List.length_cons,
    g,List.length_nil,CNF.encode_nil]
  omega

theorem size (π : CNF) (r : ℕ) :
    (pairWord (old π r)).length=cursor π r+63 ∧
    (pairWord (alt π r)).length=cursor π r+63 := by
  obtain ⟨a,b⟩ := raw_size π r
  simp only [pairWord,pair_length,List.length_cons,List.length_nil,cursor,segment,doubleBits_length,
    List.length_append,tag_length,a,b]
  omega

theorem longer_edge (π : CNF) (r : ℕ) :
    ∃ s, pairWord (old π r)=segment π r++(true::s) := by
  let z := List.replicate 25 true ++ [false,true,true,false]
  have a : (old π r).encode=(π.encode++tag r)++(true::z) := by
    rw [old,CNF.encode_append,spell,longer]
    simp only [List.append_assoc,CNF.encode_nil];rfl
  refine ⟨true::pair z [true,true],?_⟩
  rw [pairWord,a]
  simp only [pair,delimit,segment,doubleBits,List.flatMap_append,List.append_assoc]
  rfl

theorem shorter_edge (π : CNF) (r : ℕ) :
    ∃ s, pairWord (alt π r)=segment π r++(false::s) := by
  let z := true::true::false::(CNF.encode [guard])
  have a : (alt π r).encode=(π.encode++tag r)++(false::z) := by
    rw [alt,CNF.encode_append,spell,List.append_assoc]
  refine ⟨false::pair z [true,true],?_⟩
  rw [pairWord,a]
  simp only [pair,delimit,segment,doubleBits,List.flatMap_append,List.append_assoc]
  rfl

theorem prefix_pair (π : CNF) (r : ℕ) :
    agrees (pairWord (old π r)) (pairWord (alt π r)) (cursor π r) ∧
    tape (pairWord (old π r)) (cursor π r)=Γ.one ∧
    tape (pairWord (alt π r)) (cursor π r)=Γ.zero := by
  obtain ⟨_,h⟩ := longer_edge π r
  obtain ⟨_,k⟩ := shorter_edge π r
  exact ⟨common h k rfl,letter h rfl,letter k rfl⟩

def π0 (f : CNF) := Pinned.exact3 (Screen.source true f)
def room (f : CNF) := Static.pad (π0 f).encode.length 2 - 13
def other (f : CNF) := pairWord (alt (π0 f) (room f))
def base (f : CNF) := Screen.board true f
def cut (f : CNF) := cursor (π0 f) (room f)
theorem legal (f : CNF) : (π0 f).Is3CNF := CNF.to3Aux_is3CNF _ _

theorem original (f : CNF) : base f=pairWord (old (π0 f) (room f)) := by
  let m := (π0 f).encode.length
  have enough : 13≤Static.pad m 2 := by
    have grow := Nat.lt_size_self (Static.target m 2)
    have pos : 30≤Static.target m 2 := by unfold Static.target;omega
    rw [Static.pad,Nat.pow_succ];omega
  have e : room f+13=Static.pad m 2 := Nat.sub_add_cancel enough
  rw [old,e]
  rfl

theorem bounds (f : CNF) :
    (base f).length=cut f+63 ∧ (other f).length=(base f).length ∧
    agrees (base f) (other f) (cut f) ∧
    tape (base f) (cut f)=Γ.one ∧ tape (other f) (cut f)=Γ.zero := by
  rw [original]
  obtain ⟨u,v⟩ := size (π0 f) (room f)
  exact ⟨u,v.trans u.symm,prefix_pair _ _⟩

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.prefix_pair
#print axioms Elevator.Third.Tail.bounds
