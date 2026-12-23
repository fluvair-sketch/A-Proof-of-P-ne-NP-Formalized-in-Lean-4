import LiftAddress

namespace Elevator.Context
open Complexity Complexity.SAT LivePairs LiveFork FixedTests
open BalancedBlock (pack)
open scoped Classical
noncomputable section
variable {m : ℕ}

def auxBits (x : Layout m) (j : Fin m) :=
  List.ofFn fun p : Fin (6*m) => decide (splitRow p=j ∧ serial (x j)=splitCol p)
theorem accepted (x : Layout m) (j : Fin m) (b : Spec) :
    ThreeSAT.Witness (form m).encode (front x j b ++ b (serial (x j)) :: auxBits x j) := by
  refine ⟨⟨form m,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (three m)⟩
  · have len : (auxBits x j).length = 6*m := List.length_ofFn
    rw [List.length_append,(lengths x j b).2.2.2,List.length_cons,len]
    have a := size m
    omega
  · apply (semantic _ _ _ _).mpr
    intro t i
    have h : Assignment.get (b (serial (x j)) :: auxBits x j) (1+(6*t.val+i.val))=
        decide (t=j ∧ serial (x j)=i) := by
      rw [Assignment.get,Nat.add_comm,List.getElem?_cons_succ,
        List.getElem?_eq_getElem (by rw [auxBits,List.length_ofFn];omega)]
      simp only [auxBits,List.getElem_ofFn]
      change decide (splitRow (position t i)=j ∧ serial (x j)=splitCol (position t i))=_
      rw [(pos t i).1,(pos t i).2]
    rw [h,decide_eq_true_eq]
    exact ⟨fun e g => ⟨g,by rw [← g];exact e⟩,fun p => by rw [← p.2];rfl⟩

theorem choose_bit {x : Layout m} {j : Fin m} {b : Spec} {s : W}
    (ok : ThreeSAT.Witness (form m).encode (front x j b ++ s)) :
    Assignment.get s 0=b (serial (x j)) ∧
    Assignment.get s (1+(6*j.val+(serial (x j)).val))=true := by
  obtain ⟨⟨g,e,_,sat⟩,_⟩ := ok
  have eq : form m=g := CNF.encode_injective e
  subst g
  have h := (semantic x j b s).mp sat j (serial (x j))
  exact ⟨h.2 (h.1 rfl rfl),h.1 rfl rfl⟩

theorem forced (x : Layout m) (j : Fin m) (b : Spec) :
    Forced (finalQ x j b) (b (serial (x j))) := by
  constructor
  · intro h
    change ThreeSAT.Witness (form m).encode (front x j b) at h
    rw [← List.append_nil (front x j b)] at h
    have bad := (choose_bit h).2
    simp [Assignment.get] at bad
  · intro d
    constructor
    · rintro ⟨v,a,t,ht⟩
      change (front x j b ++ [d]) ++ t = v at ht
      rw [← ht,List.append_assoc] at a
      exact (choose_bit a).1
    · rintro rfl
      exact ⟨_,accepted x j b,auxBits x j,List.append_assoc _ _ _⟩

def line (X : World → Layout m) (j : Fin m) : Family := fun w b => finalQ (X w) j b

theorem zero (p q : Query) : EqualReturn.exposed 0 p=EqualReturn.exposed 0 q := rfl

theorem scene {X : World → Layout m} {j : Fin m} (e : ∀ w, X w j=w) :
    Scene 0 (line X j) := by
  refine ⟨?_,?_,fun _ _ _ => zero _ _⟩
  · intro w b
    have g := forced (X w) j b
    rw [e] at g
    exact g
  · intro u v b c
    have len := (lengths (X u) j b).2.2.1.trans (lengths (X v) j c).2.2.1.symm
    exact EqualCode.board len (form m).encode []

theorem before_phys (x z : Layout m) : EqualReturn.Physical (before x) (before z) := by
  have eq : (faces x).length=(faces z).length := by simp only [faces,List.length_ofFn]
  exact EqualCode.board eq (form m).encode []

end
end Elevator.Context
#print axioms Elevator.Context.forced
#print axioms Elevator.Context.scene
#print axioms Elevator.Context.before_phys
