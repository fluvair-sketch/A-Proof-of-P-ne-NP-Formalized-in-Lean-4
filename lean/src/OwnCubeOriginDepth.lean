import OwnCubeOriginHard

/-! The actual reader is queried at every prefix of the signed
request followed by a final false bit. The schedule in the proof
is a description of the observations, not an extra SAT input. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Complexity.SAT
open PNP.Weaving (Supply)
open PNP.Replay (Slot Square)
open Pairs (Input)
namespace IndexSAT.Switch
variable {p : Bits} {n E k l : ℕ} (s : Supply) (P : Pairs p n) (x y : Input n)
    (z : Bits) (f : Slot E → Input n)

def request := check y++[false]
def response (k : ℕ) :=
  s.reader.answers (encode P z) (tape P x++(request y).take k)

def level (n : ℕ) (z : Bits) (k : ℕ) :=
  if k≤n+n ∧ z∈SAT.language then 0 else k

theorem monotone (h : k≤l) : level n z k≤level n z l := by
  unfold level
  split
  · exact Nat.zero_le _
  next off =>
    split
    · next done => exact False.elim (off ⟨h.trans done.1,done.2⟩)
    exact h

theorem before (h : k≤n+n) : response s P x y z k=true ↔
    reply s P x ((check y).take k)=true ∨ z∈SAT.language := by
  rw [response,s.correct,request,List.take_append_of_le_length (h.trans_eq (len y).symm),
    printed,before_last P x y (canonical z).1,reply,s.correct,(canonical z).2]

theorem after (h : n+n<k) : response s P x y z k=true ↔ x=y := by
  have size : (request y).length≤k := by
    rw [request,List.length_append,len,List.length_singleton];exact h
  rw [response,s.correct,List.take_of_length_le size,request,←List.append_assoc,closed]

theorem actual_level (k : ℕ) :
    response s P x y z k=reply s P x ((check y).take (level n z k)) := by
  apply Bool.eq_iff_iff.mpr
  by_cases stop : k≤n+n
  · rw [before s P x y z stop,level]
    by_cases yes : z∈SAT.language
    · simp [stop,yes,old]
    simp [yes]
  rw [after s P x y z (lt_of_not_ge stop),level,ite_eq_right (by simp [stop]),
    List.take_of_length_le ((len y).trans_le (le_of_not_ge stop)),diagonal]

theorem first (k : ℕ) (i : Slot E) :
    i∈(Finset.univ.filter (fun j => response s P (f i) (f j) z k=true)) := by
  rw [Finset.mem_filter,actual_level,prefix_answer]
  exact ⟨Finset.mem_univ _,Compare.self ..⟩

def leader (k : ℕ) (i : Slot E) :=
  (Finset.univ.filter (fun j => response s P (f i) (f j) z k=true)).min'
    ⟨i,first s P z f k i⟩

theorem equal (k : ℕ) :
    leader s P z f k=IndexSAT.leader s P f (level n z k) := by
  funext i
  unfold leader IndexSAT.leader possible
  simp only [actual_level]

def paid (k : ℕ) := Finset.univ.image (leader s P z f k)
def fixup (k : ℕ) := Finset.univ \ paid s P z f k

theorem paid_eq (k : ℕ) : paid s P z f k=IndexSAT.paid s P f (level n z k) := by
  rw [paid,equal];rfl

theorem up (h : k≤l) : paid s P z f k⊆paid s P z f l := by
  rw [paid_eq,paid_eq]
  exact growing s P f (monotone z h)

theorem cost_before (inj : Function.Injective f) :
    (paid s P z f (n+n)).card=if z∈SAT.language then 1 else 2^E := by
  rw [paid_eq,level]
  by_cases sat : z∈SAT.language
  · simp only [sat,le_refl,and_self,ite_true,initial_count]
  simp only [sat,and_false,ite_false,end_count s P f inj]

theorem cost_after (inj : Function.Injective f) :
    (paid s P z f (n+n+1)).card=2^E := by
  have eq : possible s P f (n+n+1)=possible s P f (n+n) := by
    funext i
    ext j
    simp only [possible,Finset.mem_filter,List.take_of_length_le
      ((len (f j)).trans_le (Nat.le_succ _)),List.take_of_length_le (len (f j)).le]
  have heads : IndexSAT.leader s P f (n+n+1)=IndexSAT.leader s P f (n+n) := by
    funext i
    unfold IndexSAT.leader
    simp only [eq]
  rw [paid_eq,level,ite_eq_right (by omega),IndexSAT.paid,heads]
  exact end_count s P f inj

theorem names (inj : Function.Injective f) (wide : 0<E) :
    NPComplete {z | (paid s P z f (n+n)).card=1} := by
  have eq : {z | (paid s P z f (n+n)).card=1}=SAT.language := by
    ext z
    rw [Set.mem_ofPred_eq,cost_before s P z f inj]
    by_cases yes : z∈SAT.language <;> simp [yes,wide.ne']
  rw [eq]
  exact SAT.NPComplete_language
end IndexSAT.Switch

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.actual_level
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.equal
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.cost_before
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.cost_after
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.names
