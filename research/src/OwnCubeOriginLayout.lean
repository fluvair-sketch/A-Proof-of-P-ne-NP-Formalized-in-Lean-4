import OwnCubeOriginBoundary

/-! All index requests use one actual list format, with an
unchanged unary count. The first suffix access is independent
of which index was requested. The two prefixes may reach it at
different times. -/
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

open Feedback.Native (pack chooses)
open Needle (sim Probe Memory)
namespace Pairs
variable {p : Bits} {n k : ℕ} {T : Finset Bits} {F : Bits → Bits}
    (P : Pairs p n) (x y : Input n) (i j : Fin n)
    {M : TM k} {U : ℕ → ℕ}

def rows (n : ℕ) (T : Finset Bits) := n+(T.card-2)
def bodyStart (n : ℕ) (T : Finset Bits) := 2*rows n T+2
def border (p : Bits) (n : ℕ) (T : Finset Bits) := bodyStart n T+n*Shore.width p
def data (T : Finset Bits) := Inspect.part (P.full x i T)

theorem rest_size (core : Core p T) : (P.rest i T).length=T.card-2 := by
  have a := all_cores core (P.required i false)
  have b := all_cores core (P.required i true)
  have other : P.row i true≠P.row i false := fun e => Bool.false_ne_true (P.different _ _ _ _ e).2.symm
  rw [rest,Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨other,b⟩),
    Finset.card_erase_of_mem a]
  omega

theorem full_size (core : Core p T) : (P.full x i T).length=rows n T := by
  rw [full,rows,List.length_append,P.size,P.rest_size i core]

theorem shape (core : Core p T) :
    P.data x i T = Inspect.front (rows n T) (P.first x) ++ (P.rest i T).flatten := by
  rw [data,Inspect.part,P.full_size x i core,pair,full,List.flatten_append,Inspect.front,
    List.append_assoc]

theorem front_size (T : Finset Bits) :
    (Inspect.front (rows n T) (P.first x)).length=border p n T := by
  rw [Inspect.front,List.length_append,delimit_length,List.length_replicate,
    Inspect.flat (P.typed x),P.size]
  rfl

theorem initial (core : Core p T) {l : ℕ} (low : l<border p n T) :
    (P.data x i T)[l]?=(P.data x j T)[l]? := by
  have short := low.trans_eq (P.front_size x T).symm
  rw [P.shape x i core,P.shape x j core,List.getElem?_append_left short,
    List.getElem?_append_left short]

theorem tail (core : Core p T) {l : ℕ} (high : border p n T≤l) :
    (P.data x i T)[l]?=(P.data y i T)[l]? := by
  rw [P.shape x i core,P.shape y i core,
    List.getElem?_append_right ((P.front_size x T).trans_le high),
    List.getElem?_append_right ((P.front_size y T).trans_le high),P.front_size,P.front_size]

theorem changed (core : Core p T) {l : ℕ}
    (ne : (P.data x i T)[l]?≠(P.data y i T)[l]?) :
    bodyStart n T≤l ∧ l<border p n T := by
  refine ⟨le_of_not_gt fun low => ne ?_,lt_of_not_ge fun high => ne (P.tail x y i core high)⟩
  have le : l<(delimit (List.replicate (rows n T) true)).length := by
    rw [delimit_length,List.length_replicate];exact low
  rw [data,data,Inspect.part,Inspect.part,P.full_size x i core,P.full_size y i core,
    pair,pair,List.getElem?_append_left le,List.getElem?_append_left le]

theorem later_index (core : Core p T) (choice : chooses F) (ne : i≠j) :
    P.later F T x i≠P.later F T x j := by
  intro eq
  have a : P.later F T x i∈cover p (P.full x i T).toFinset := P.winner x i core choice
  rw [eq] at a
  apply P.unused x j core (P.winner x j core choice)
  exact a.2 _ (List.mem_toFinset.mpr (((P.facet x i core).exactSet _).mpr
    ⟨all_cores core (P.required _ _),fun e => ne ((P.different _ _ _ _ e).1.symm)⟩))

theorem later_input (core : Core p T) (choice : chooses F) (ne : x i≠y i) :
    P.later F T x i≠P.later F T y i := by
  intro eq
  have a : P.later F T x i∈cover p (P.full x i T).toFinset := P.winner x i core choice
  rw [eq] at a
  exact Set.disjoint_left.mp (P.incompatible x y i core ne) a (P.winner y i core choice)

theorem answer (T : Finset Bits) (run : M.ComputesInTime F U) :
    ∃ t, (sim M p).answer (P.data x i T) t=some (P.later F T x i) := by
  obtain ⟨v,t,_,path,h,yes⟩ := run (pack p (P.full x i T))
  exact ⟨t,Needle.at_halt M p path h yes⟩

structure Cut (P : Pairs p n) (T : Finset Bits) (M : TM k) where
  clock : Input n → ℕ
  record : Input n → Memory M
  first : ∀ x i, History.First (sim M p) (P.data x i T) (border p n T) (clock x)
  known : ∀ x i, (sim M p).state (P.data x i T) (clock x)=record x

theorem make (core : Core p T) (choice : chooses F) (run : M.ComputesInTime F U)
    (two : 2≤n) : Nonempty (Cut P T M) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have step (z : Input n) :
      ∃ s, History.First (sim M p) (P.data z a T) (border p n T) s := by
    obtain ⟨_,left⟩ := P.answer z a T run
    obtain ⟨_,right⟩ := P.answer z b T run
    exact History.first_exists (fun _ low => P.initial z a b core low) left right
      (P.later_index z a b core choice (by simp [a,b]))
  choose t enter using step
  have atAll (z i) := History.same_first (enter z) (y:=P.data z i T)
    (fun _ low => P.initial z a i core low)
  exact ⟨⟨t,fun z => (sim M p).state (P.data z a T) (t z),
    fun z i => (atAll z i).1,fun z i => (atAll z i).2.symm⟩⟩

end Pairs

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.shape
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.changed
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.make
