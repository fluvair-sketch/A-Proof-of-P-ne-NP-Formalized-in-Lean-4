import FWAfterEnd

/-! Physical end-of-list test. Replacing a test by a repeat of an
    already present row keeps the length of the four inputs fixed. -/
namespace FinalWeave.Parity
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees widthOK pack)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R g : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

def feasible (p : Bits) (A : List Bits) := ∃ c, agrees p c A

def board (A : List Bits) (r j z : Bits) (x y : Bool) :=
  A ++ [if x then r else z, if y then j else z]

structure Window (p : Bits) (A : List Bits) (r j z : Bits) : Prop where
  typed : widthOK p A
  left : r.length=Shore.width p
  right : j.length=Shore.width p
  repeatRow : z∈A
  acceptsL : ∃ c, agrees p c A ∧ demand p c r
  acceptsR : ∃ c, agrees p c A ∧ demand p c j

def joint (p : Bits) (A : List Bits) (r j : Bits) :=
  ∃ c, agrees p c A ∧ demand p c r ∧ demand p c j

variable (w : Window p A r j z)
include w

theorem Window.wide (x y : Bool) : widthOK p (board A r j z x y) := by
  have old := w.typed z w.repeatRow
  intro u h
  simp only [board,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · exact w.typed u h
  · rw [h]; split <;> first | exact w.left | exact old
  rw [h]; split <;> first | exact w.right | exact old

theorem Window.equal_length (x y : Bool) :
    (pack p (board A r j z x y)).length =
      2*p.length+4+(Shore.width p+2)*(A.length+2) := by
  rw [Cube.Inspect.size (w.wide x y),board,List.length_append]
  rfl

theorem Window.check (x y : Bool) (c : Bits) :
    agrees p c (board A r j z x y) ↔ agrees p c A ∧
      (x=true → demand p c r) ∧ (y=true → demand p c j) := by
  constructor
  · rintro ⟨fee,h⟩
    refine ⟨⟨fee,fun u hu => h u (List.mem_append_left _ hu)⟩,fun a => h r ?_,fun a => h j ?_⟩
    · simp [board,a]
    simp [board,a]
  rintro ⟨old,l,k⟩
  refine ⟨old.1,fun u h => ?_⟩
  simp only [board,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · exact old.2 _ h
  · rw [h];split
    · exact l (by assumption)
    exact old.2 _ w.repeatRow
  rw [h];split
  · exact k (by assumption)
  exact old.2 _ w.repeatRow

theorem Window.truth (x y : Bool) :
    feasible p (board A r j z x y) ↔ (x && y)=false ∨ joint p A r j := by
  obtain ⟨l,hl,okl⟩ := w.acceptsL
  obtain ⟨h,hh,okh⟩ := w.acceptsR
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨old,a,b⟩ := (w.check x y u).mp hu
    cases x <;> cases y <;> first | exact .inl rfl | exact .inr ⟨u,old,a rfl,b rfl⟩
  rintro (off | ⟨u,old,a,b⟩)
  · by_cases hit : x=true
    · have no : y≠true := by intro e;rw [hit,e] at off; contradiction
      exact ⟨l,(w.check _ _ _).mpr ⟨hl,fun _ => okl,fun b => (no b).elim⟩⟩
    exact ⟨h,(w.check _ _ _).mpr ⟨hh,fun a => (hit a).elim,fun _ => okh⟩⟩
  exact ⟨u,(w.check _ _ _).mpr ⟨old,fun _ => a,fun _ => b⟩⟩

omit w
theorem listed (a : Trail.Final F H p n T) {b k : ℕ} (bk : b≤k) (kn : k<n) :
    agrees p (Trail.answer F H p k) (log F H p b).tests := by
  refine ⟨(a.rows _ kn).2.1.2.1,fun r h => ?_⟩
  obtain ⟨u,lt,rfl⟩ := (a.mem (bk.trans kn.le)).mp h
  exact Classical.byContradiction fun no => (lt.trans_le bk).ne
    ((a.diagonal kn ((lt.trans_le bk).trans kn)).mp no)

theorem last_two (a : Trail.Final F H p n T) (positive : 0<t) (live : t+2≤n) :
    let past := (log F H p t).tests
    let i := failure F H p t
    let k := failure F H p (t+1)
    Window p past i k (failure F H p 0) ∧ (joint p past i k ↔ t+2<n) ∧
      (log F H p (t+2)).tests=k::i::past := by
  intro past i k
  have first : t<n := by omega
  have next : t+1<n := by omega
  have add : (log F H p (t+2)).tests=k::i::past := by
    rw [(a.rows (t+1) next).2.2.2.1,(a.rows t first).2.2.2.1]
    rfl
  have yes : Window p past i k (failure F H p 0) := by
    refine ⟨(a.prefixAt _ first.le).1.typed,a.core.typed _ (a.rows _ first).2.1.1,
      a.core.typed _ (a.rows _ next).2.1.1,
      (a.mem first.le).mpr ⟨0,positive,rfl⟩,
      ⟨_,listed a (Nat.le_succ t) next,?_⟩,⟨_,listed a le_rfl first,?_⟩⟩
    · exact Classical.byContradiction fun no => (Nat.ne_of_lt (Nat.lt_succ_self t))
        ((a.diagonal next first).mp no)
    exact Classical.byContradiction fun no => (Nat.ne_of_gt (Nat.lt_succ_self t))
      ((a.diagonal first next).mp no)
  refine ⟨yes,⟨?_,?_⟩,add⟩
  · rintro ⟨u,old,hi,hk⟩
    by_contra! stop
    have eq := Nat.le_antisymm live stop
    obtain ⟨b,lt,miss⟩ := Borrow.last_row a old.1
    have inLog : failure F H p b∈(log F H p (t+2)).tests :=
      (a.mem live).mpr ⟨b,lt.trans_eq eq.symm,rfl⟩
    rw [add,List.mem_cons,List.mem_cons] at inLog
    rcases inLog with h|h|h
    · exact miss (h.symm ▸ hk)
    · exact miss (h.symm ▸ hi)
    exact miss (old.2 _ h)
  intro more
  have all := listed a le_rfl more
  rw [add] at all
  exact ⟨_,⟨all.1,fun z h => all.2 z (by simp [h])⟩,
    all.2 _ (by simp),all.2 _ (by simp)⟩

end
end FinalWeave.Parity
#print axioms FinalWeave.Parity.Window.equal_length
#print axioms FinalWeave.Parity.Window.truth
#print axioms FinalWeave.Parity.listed
#print axioms FinalWeave.Parity.last_two
