import RingFibre
import ISeam

/-! Embed the known equality/disequality source into ONE actual
K15 formula. The free slot address has two bits. Guard position 6
is complementary to the single shifted source control at position
10. The zero branch always has the straight positive certificate.
There is just one copy of either data column. -/
namespace Elevator.Wall
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange BarrierRoundTrip
open Weave.OddCube (Corner origin add)
open PanelFormula (candidate)
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

def lock : CNF := Pinned.units ++
  [[⟨true,6⟩,⟨true,10⟩,⟨true,10⟩],[⟨false,6⟩,⟨false,10⟩,⟨false,10⟩]]
def body (φ : CNF) := lock ++ φ.mapVar (·+10)
def complete (φ : CNF) := body φ ++ Static.finish 2 (body φ).encode.length
def board (φ : CNF) := pair (complete φ).encode [true,true]
def sealAt (φ : CNF) : LivePairs.Query := ((complete φ).encode,[])

theorem typing {φ : CNF} (h : φ.Is3CNF) : (complete φ).Is3CNF := by
  intro c mem
  rcases List.mem_append.mp mem with a|p
  · rcases List.mem_append.mp a with l|r
    · exact (by decide : lock.Is3CNF) c l
    · exact h.mapVar _ c r
  · rw [List.mem_singleton.mp p];rfl

theorem fixed : lock.encode.length=210 := by
  simp only [lock,Pinned.units,Lift.unitClause,List.cons_append,List.nil_append,
    CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar]

theorem body_width {φ : CNF} (h : φ.Is3CNF) :
    (body φ).encode.length=210+(φ.encode.length+60*φ.length) := by
  rw [body,CNF.encode_append,List.length_append,fixed,Floor.shift_length _ h]

theorem length (φ : CNF) :
    (complete φ).encode.length=(body φ).encode.length+
      (14+2*Static.pad (body φ).encode.length 2) := by
  rw [complete,CNF.encode_append,List.length_append]
  simp only [Static.finish,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar]
  omega

theorem power (φ : CNF) :
    (complete φ).encode.length+46=2^(Nat.size (Static.target (body φ).encode.length 2)+2) := by
  let m := (body φ).encode.length
  have even : m%2=0 := Lift.encode_even _
  have room := Nat.lt_size_self (Static.target m 2)
  have eq : 2*Static.target m 2=m+60 := by unfold Static.target;omega
  rw [length,Nat.pow_add 2 _ 2,show (2:ℕ)^2=4 by rfl]
  unfold Static.pad
  rw [Nat.pow_succ];dsimp only [m] at *;omega

theorem cell_lock (w : W) :
    CNF.eval w lock=true ↔ Assignment.get w 0=true ∧ Assignment.get w 2=true ∧
      Assignment.get w 4=false ∧ Assignment.get w 10=(!Assignment.get w 6) := by
  simp only [lock,Pinned.units,Lift.unitClause,List.cons_append,List.nil_append,CNF.eval_cons,
    CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval,Lit.negVar]
  generalize Assignment.get w 0 = a
  generalize Assignment.get w 2 = b
  generalize Assignment.get w 4 = c
  generalize Assignment.get w 6 = d
  generalize Assignment.get w 10 = e
  revert a b c d e;decide

theorem unpack (φ : CNF) (p w : W) (sz : p.length=10) :
    CNF.eval (p++w) (complete φ)=true ↔
      CNF.eval (p++w) lock=true ∧ CNF.eval w φ=true := by
  have taut : CNF.eval (p++w) (Static.finish 2 (body φ).encode.length)=true := by
    simp only [Static.finish,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,Lit.eval,
      Lit.negVar,Lit.pos]
    cases Assignment.get (p++w) 0 <;> simp
  have shift : CNF.eval (p++w) (φ.mapVar (·+10))=CNF.eval w φ := by
    apply CNF.eval_mapVar_eq
    intro c _ l _
    rw [Assignment.get,List.getElem?_append_right (by rw [sz];omega),sz,Nat.add_sub_cancel]
    rfl
  rw [complete,CNF.eval_append,taut,Bool.and_true,body,CNF.eval_append,shift,Bool.and_eq_true]

theorem gate (a w : W) (two : a.length=2) (r : Corner) :
    CNF.eval ((candidate r++a)++w) lock=true ↔
      r.1=false ∧ r.2.1=false ∧ Assignment.get w 0=r.2.2 := by
  rw [cell_lock,Floor.beyond _ (by rw [List.length_append,PanelFormula.length_candidate,two]) w]
  change ((!r.1)=true ∧ (!r.2.1)=true ∧ false=false ∧ Assignment.get w 0=(!(!r.2.2))) ↔ _
  simp

theorem give {φ : CNF} {a w : W} {r : Corner} (two : a.length=2)
    (t : ThreeSAT.Witness φ.encode w) (cfg : r.1=false ∧ r.2.1=false ∧ Assignment.get w 0=r.2.2) :
    ThreeSAT.Witness (complete φ).encode ((candidate r++a)++w) := by
  obtain ⟨⟨ψ,e,limit,h⟩,ok⟩ := t
  have eq := CNF.encode_injective e
  subst ψ
  have three := (ThreeSAT.Syntax.encode_mem_language_iff _).mp ok
  have L : (candidate r++a).length=10 := by rw [List.length_append,PanelFormula.length_candidate,two]
  refine ⟨⟨_,rfl,?_,(unpack _ _ _ L).mpr ⟨(gate _ _ two r).mpr cfg,h⟩⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (typing three)⟩
  rw [List.length_append,L,length,body_width three];omega

variable {k : ℕ} (u v : Inside.Data k)
def src (u v : Inside.Data k) := Inside.formula u v
def input (u v : Inside.Data k) := board (src u v)
theorem empty_arm (a : W) (two : a.length=2) :
    ThreeSAT.Witness (complete (src u v)).encode (Pinned.easy++a) := by
  have p := give (φ:=src u v) (w:=[]) (r:=origin) two (Inside.blank u v) ⟨rfl,rfl,rfl⟩
  rw [List.append_nil] at p
  exact p

theorem address_truth (a : W) (two : a.length=2) (r : Corner) :
    PNP.PrefixLanguage.Live (complete (src u v)).encode (candidate r++a) ↔
    r = origin ∨ r=Pinned.switch ∧ u≠v := by
  constructor
  · rintro ⟨z,⟨⟨g,e,_,ev⟩,_⟩,t,pre⟩
    have eq := CNF.encode_injective e
    subst g
    rw [← pre] at ev
    have size : (candidate r++a).length=10 := by rw [List.length_append,PanelFormula.length_candidate,two]
    obtain ⟨ok,sat⟩ := (unpack _ _ _ size).mp ev
    obtain ⟨p,q,w⟩ := (gate _ _ two _).mp ok
    rcases r with ⟨x,y,b⟩
    change x=false at p
    change y=false at q
    subst x;subst y
    cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl,Inside.unequal u v (a:=Assignment.get t) sat w⟩
  · rintro (rfl|⟨rfl,diff⟩)
    · exact ⟨_,empty_arm _ _ _ two,List.prefix_rfl⟩
    · obtain ⟨w,t,h⟩ := (Inside.switch u v).mpr diff
      exact ⟨_,give (φ:=src u v) (r:=Pinned.switch) two t ⟨rfl,rfl,h⟩,List.prefix_append _ _⟩

end
end Elevator.Wall
#print axioms Elevator.Wall.power
#print axioms Elevator.Wall.give
#print axioms Elevator.Wall.address_truth
