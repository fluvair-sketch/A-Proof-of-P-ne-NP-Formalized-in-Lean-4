import VLQuota

/-!
One family of globally correct FP functions. All use the same cutoff
and the same public reply outside it. A query to an arbitrary word can
observe at most the membership of a single tag of the hidden set.
Only access by value is limited. No claim about inspection of code.
-/
namespace VerifierLift.Query
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open Known (ID cellAt correct earlier reply eligible)
variable {x y : Word} {m t : ℕ}

def table (y : Word) (D : Finset (ID m)) := D.image (cellAt y)

def program (y : Word) (D : Finset (ID m)) (z : Word) :=
  if z.length ≤ Known.cutoff y.length then Known.wanted (table y D) z else reply z

theorem cost (y : Word) (D : Finset (ID m)) :
    program y D ∈ FP ∧ correct (program y D) := by
  let L := Known.cutoff y.length
  have part := mem_FP_of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const L))
    (L:=L) (fun _ => List.length_take_le _ _) (Known.wanted (table y D))
  have p := (FPPred.le (UnaryFn.length id_mem_FP) (UnaryFn.const L)).ite_mem_FP
    part Known.public_fp
  constructor
  · apply mem_FP_of_eq p
    intro z
    by_cases e : z.length≤L
    · change (if z.length≤L then Known.wanted _ (z.take L) else _) =
        if z.length≤L then Known.wanted _ z else _
      rw [ite_eq_left e,ite_eq_left e,List.take_of_length_le e]
    · change (if z.length≤L then Known.wanted _ (z.take L) else _) =
        if z.length≤L then Known.wanted _ z else _
      rw [ite_eq_right e,ite_eq_right e]
  · intro v a h
    unfold program
    split
    · exact Known.correct_wanted _ _ _ h
    · exact (Known.answer v a h).1

theorem read (y : Word) (D : Finset (ID m)) (a : Word) (ha : a.length=Shores.span y) :
    program y D (pair y a) =
    if a∈table y D then earlier a else Loop.perm y a := by
  have small : (pair y a).length ≤ Known.cutoff y.length := by
    rw [pair_length,ha,Shores.span,Known.cutoff]
  rw [program,ite_eq_left small,Known.wanted,pairSnd_pair,pairFst_pair]

def input (x : Word) (m : ℕ) := Anchor.board (m+2) x
def oracle (x : Word) (D : Finset (ID m)) := program (input x m) D

theorem ok (x : Word) (i : ID m) : eligible (input x m) (cellAt (input x m) i) :=
  Known.allowed _ (Nat.length_toBitsLE _ _) _

theorem different (y : Word) : Function.Injective (cellAt (m:=m) y) := by
  intro i j h
  have e := Anchor.injective y (t:=true::(Known.tags m i++[true]))
    (s:=true::(Known.tags m j++[true])) (by simp [Known.tags]) h
  simp only [List.cons.injEq,true_and,List.append_cancel_right_eq] at e
  exact Known.distinct (m:=m) (n:=2^m) le_rfl e

theorem member (y : Word) (D : Finset (ID m)) (i : ID m) :
    cellAt y i ∈ table y D ↔ i∈D :=
  by simp [table,(different (m:=m) y).eq_iff]

theorem amount (x : Word) (D : Finset (ID m)) :
    Known.debt (oracle x D) (input x m)=D.card := by
  let y := input x m
  have forced : Known.compulsory (oracle x D) y D := by
    intro i mem
    unfold oracle
    rw [read _ _ _ (ok x i).1.1.1,ite_eq_left ((member _ D i).mpr mem)]
    have hit := (Known.answer _ _ (ok x i)).2
    rwa [Known.reply,pairSnd_pair] at hit
  have cap : Known.debt (oracle x D) y ≤ (table y D).card :=
    Known.ceiling _ (fun a ha no => by rw [oracle,read _ _ _ ha,ite_eq_right no])
  exact le_antisymm (cap.trans Finset.card_image_le) (Known.marked D forced)

theorem amplified (ht : 2≤t) (x : Word) (D : Finset (ID m)) :
    Fault.High t (oracle x D) (input x m) ↔ D.Nonempty := by
  rw [Fault.jump ht,amount,← Nat.pos_iff_ne_zero,Finset.card_pos]

theorem same (x : Word) (i : ID m) (z : Word)
    (off : pairSnd z ≠ cellAt (input x m) i) :
    oracle x (∅ : Finset (ID m)) z = oracle x {i} z := by
  simp [oracle,program,Known.wanted,table,off]

/-- An explicit one-call method to read one mark. In the unmarked
case the strictly earlier public companion is accepted in the target
row and therefore no later than the true predecessor. -/
theorem hit (x : Word) (D : Finset (ID m)) (i : ID m) :
    oracle x D (pair (input x m) (cellAt (input x m) i)) =
      earlier (cellAt (input x m) i) ↔ i∈D := by
  let y := input x m
  let u := Known.tags m i
  let a := Known.probe y u true
  let w := Known.probe y u false
  have v : eligible y a := ok x i
  have r : Loop.live y w := (Known.allowed (m:=m) x (t:=u) (Nat.length_toBitsLE _ _) false).1
  have le : w ≤ Loop.perm y a := (Loop.predecessor v.1).2 _ r.1 (Known.before _ _)
  have lt : earlier a < w := Known.first_lower _ _ _ _
  have ne : Loop.perm y a≠earlier a := (lt.trans_le le).ne.symm
  change program y D (pair y (cellAt y i))=earlier (cellAt y i) ↔ _
  rw [read y D (cellAt y i) v.1.1.1]
  by_cases d : i∈D
  · rw [ite_eq_left ((member y D i).mpr d)];exact iff_of_true rfl d
  · rw [ite_eq_right (mt (member y D i).mp d)]
    exact iff_of_false ne d

end
end VerifierLift.Query
