import WitnessScreen

/-! The public words have equal length, with an identical CNF
suffix. The fourth clause also separates them syntactically from
every one of the old public test boards, on either side. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def front (b : Bool) : CNF := Pinned.units ++
  [[Lit.pos 6,Lit.negVar 11,Lit.negVar 11],[Lit.pos 6,Lit.negVar 12,Lit.negVar 12],
   [Lit.pos 6,Lit.pos 13,Lit.pos 13],[Lit.pos 6,⟨b,13⟩,⟨b,13⟩]]
def rear (φ : CNF) := Pinned.inner (φ.mapVar (·+6))

theorem length_front (b : Bool) : (front b).encode.length=(front false).encode.length := by
  simp only [front,Pinned.units,Lift.unitClause,List.cons_append,List.nil_append,
    CNF.length_encode,Clause.length_encode,List.foldr_cons,Lit.encodeRaw_length]

theorem counter (b : Bool) (φ : CNF) :
    Pinned.counter (source b φ)=Pinned.counter (source false φ) := by
  simp only [Pinned.counter,Pinned.gated,Pinned.inner,Pinned.translate,source,pins,List.cons_append,
    List.nil_append,List.map_cons,Clause.mapVar,List.map_nil,CNF.encode_append,List.length_append,
    CNF.length_encode,Clause.length_encode,List.foldr_cons,Lit.encodeRaw_length,Lit.mapVar]

theorem strip (b : Bool) (φ : CNF) (j : ℕ) :
    (CNF.to3Aux j (Pinned.gated (source b φ))).1=front b++(CNF.to3Aux j (rear φ)).1 := by
  change (CNF.to3Aux j
    ([Lift.unitClause 0,Lift.unitClause 2,[Lit.negVar 4,Lit.negVar 4,Lit.negVar 4],
      [Lit.pos 6,Lit.negVar 11],[Lit.pos 6,Lit.negVar 12],[Lit.pos 6,Lit.pos 13],
      [Lit.pos 6,⟨b,13⟩]]++rear φ)).1=_
  simp only [List.cons_append,List.nil_append,Lift.unitClause,CNF.to3Aux,Clause.to3CNF]
  rfl

def rest (φ : CNF) := (CNF.to3Aux (Pinned.counter (source false φ)) (rear φ)).1
def tail (φ : CNF) := rest φ ++ Static.finish 2 ((front false).encode.length+(rest φ).encode.length)

theorem fixed (b : Bool) (φ : CNF) :
    Static.formula (source b φ) 2=front b++tail φ := by
  have t : Pinned.exact3 (source b φ)=front b++rest φ := by
    rw [Pinned.exact3,strip,counter];rfl
  rw [Static.formula,t,CNF.encode_append,List.length_append,length_front,List.append_assoc];rfl

theorem same_size (φ : CNF) : (board false φ).length=(board true φ).length := by
  simp only [board,Static.pack,pair_length,fixed,CNF.encode_append,List.length_append]
  rw [length_front true]

theorem outside (b : Bool) (φ : CNF) : ¬Outside.onWall (board b φ) := by
  rintro ⟨k,u,v,p⟩
  have e := congrArg pairFst p
  simp only [board,Static.pack,Wall.input,Wall.board,pairFst_pair] at e
  have equal := CNF.encode_injective e
  rw [fixed] at equal
  have bad := congrArg (fun z : CNF => z[3]?) equal
  change some [Lit.pos 6,Lit.negVar 11,Lit.negVar 11]=
    some [Lit.pos 6,Lit.pos 10,Lit.pos 10] at bad
  exact (by decide : some [Lit.pos 6,Lit.negVar 11,Lit.negVar 11]≠
    some [Lit.pos 6,Lit.pos 10,Lit.pos 10]) bad

theorem distinct (φ : CNF) : board false φ≠board true φ := by
  intro p
  have e := congrArg pairFst p
  simp only [board,Static.pack,pairFst_pair] at e
  have eq := CNF.encode_injective e
  rw [fixed,fixed] at eq
  exact (by decide : front false≠front true) (List.append_cancel_right eq)

end
end Elevator.Screen
#print axioms Elevator.Screen.fixed
#print axioms Elevator.Screen.same_size
#print axioms Elevator.Screen.outside
