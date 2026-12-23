import MiddleFinal

/-!
State the source task directly in terms of genuine SAT witnesses.
No reference to the compression occurs in rawQuestion. In the last
example two different, same-size original formulas even have disjoint
sets of witnesses, although their exposed middle boards and both
fresh expansions are identical for every list of public requests.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def rawQuestion (q t : W) :=
  ∃ b : Bool, ∃ x : W, cert q b x ∧
    ∀ i < (pairFst (pairSnd t)).length, ∃ d : Bool, ∃ y : W, cert q d y ∧
      (read (pairFst t) 0=true → d=b) ∧
      (read (pairFst (pairSnd t)) i,read (pairSnd (pairSnd t)) i)≠lost d

def original : Language := {z | rawQuestion (pairFst z) (pairSnd z)}

theorem witness_side (q t : W) :
    rawQuestion q t ↔ asks (board (possibilities q) t) := by
  simp only [rawQuestion,asks,fits,mode,size,col,taskAt,board,pairFst_pair,pairSnd_pair,
    state,decode_wire,on_branch]
  constructor
  · rintro ⟨b,x,p,all⟩
    refine ⟨b,⟨x,p⟩,fun i h => ?_⟩
    obtain ⟨d,y,e,v,w⟩ := all i h
    exact ⟨d,⟨y,e⟩,v,w⟩
  · rintro ⟨b,⟨x,p⟩,all⟩
    refine ⟨b,x,p,fun i h => ?_⟩
    obtain ⟨d,⟨y,e⟩,v,w⟩ := all i h
    exact ⟨d,y,e,v,w⟩

theorem original_eq : original=source :=
  Set.ext fun _ => witness_side _ _

theorem independent_result :
    NPComplete original ∧ language∈P ∧ (compress∈FP ↔ P=NP) ∧
    leftBoard∈FP ∧ rightBoard∈FP ∧
    ∀ q t, rawQuestion q t ↔ rightBoard (compress (pair q t))∈ThreeSAT.language := by
  refine ⟨original_eq.symm ▸ source_complete,in_P,exact_cost,left_fast,right_fast,fun q t => ?_⟩
  rw [no_reread,rightBoard,answer,witness_side]

/-- Force X0 to the source-specific bit and X2 to true. X1 is
the live branch. The supplied prefix contains only X0. -/
def oldForm (c : Bool) : CNF := [clause 0 c c c,clause 2 true true true]
def originalBoard (c : Bool) := pair (oldForm c).encode [c]

theorem old_shape (c : Bool) :
    (oldForm c).Is3CNF ∧ (oldForm c).encode.length=40 := by
  cases c <;> decide

theorem semantics (c : Bool) (w : W) :
    CNF.eval w (oldForm c)=true ↔ Assignment.get w 0=c ∧ Assignment.get w 2=true := by
  simp only [oldForm,clause,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
  generalize Assignment.get w 0 = a
  generalize Assignment.get w 2 = b
  revert c a b;decide

theorem current (c : Bool) (w : W) (p : ThreeSAT.Witness (oldForm c).encode w) :
    Assignment.get w 0=c ∧ Assignment.get w 2=true := by
  obtain ⟨⟨φ,e,_,v⟩,_⟩ := p
  have eq : oldForm c=φ := CNF.encode_injective e
  subst φ
  exact (semantics c w).mp v

theorem incomplete (c : Bool) : ¬ThreeSAT.Witness (oldForm c).encode [c] :=
  fun p => Bool.false_ne_true (current c _ p).2

theorem reaches (c b : Bool) : cert (originalBoard c) b [c,b,true] := by
  rw [cert,originalBoard,pairFst_pair,pairSnd_pair]
  have h := old_shape c
  exact ⟨⟨⟨oldForm c,rfl,by rw [h.2];simp,(semantics c _).mpr ⟨rfl,rfl⟩⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr h.1⟩,[true],rfl⟩

theorem image (c : Bool) : possibilities (originalBoard c)=both := by
  have p (b : Bool) := (on_branch (originalBoard c) b).mpr
    (show branch (originalBoard c) b from ⟨_,reaches c b⟩)
  exact Prod.ext (p false) (p true)

theorem different : (oldForm false).encode≠(oldForm true).encode :=
  fun e => (by decide : oldForm false≠oldForm true) (CNF.encode_injective e)

theorem disjoint (w : W) : ¬(ThreeSAT.Witness (oldForm false).encode w ∧
    ThreeSAT.Witness (oldForm true).encode w) :=
  fun p => Bool.false_ne_true ((current _ _ p.1).1.symm.trans (current _ _ p.2).1)

theorem erased_source (t : W) :
    let z := fun b => pair (originalBoard b) t
    (z false).length=(z true).length ∧
    (∀ b, compress (z b)=board both t) ∧
    (leftBoard (compress (z false))=leftBoard (compress (z true))) ∧
    (rightBoard (compress (z false))=rightBoard (compress (z true))) ∧
    (rawQuestion (originalBoard false) t ↔ rawQuestion (originalBoard true) t) := by
  intro z
  have e (c) : compress (z c)=board both t := by
    unfold z;rw [no_reread,image]
  refine ⟨?_,e,by rw [e,e],by rw [e,e],?_⟩
  · simp only [z,originalBoard,pair_length,(old_shape false).2,(old_shape true).2,
      List.length_cons,List.length_nil]
  · rw [witness_side,witness_side,image,image]

theorem cannot_recover (t : W) (back : W → W) :
    ¬∀ b, back (compress (pair (originalBoard b) t))=(oldForm b).encode := by
  intro h
  have f := h false
  have g := h true
  rw [no_reread,image] at f g
  exact different (f.symm.trans g)

/-- Even unlimited computation cannot supply the original hidden
witness for both inputs from this one public board. -/
theorem cannot_restore (t : W) (back : W → W) :
    ¬∀ b, ThreeSAT.Witness (oldForm b).encode (back (compress (pair (originalBoard b) t))) := by
  intro h
  have f := h false
  have g := h true
  rw [no_reread,image] at f g
  exact disjoint _ ⟨f,g⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.independent_result
#print axioms Elevator.Middle.erased_source
#print axioms Elevator.Middle.cannot_recover
#print axioms Elevator.Middle.cannot_restore
