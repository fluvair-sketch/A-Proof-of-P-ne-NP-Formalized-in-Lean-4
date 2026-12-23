import OwnDonors
import OwnLongWalk

/-! Actual donors all carry the same raw time, three heads
and control state. Each donor is a fully qualified deterministic
packet, not a free assignment to unseen cells. -/
namespace CoastlineQ.Own.Witnesses
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Lineage
open NativeJoin (Old)
open Donors (Slot)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A) (U : Qualified A → Prop)

structure Family : Prop where
  here : U x
  same : ∀ y, U y → length A y=length A x
  positive : ∀ y, U y → 0<y.val

def atTime (t : ℕ) (y : Qualified A) := Motion.frame (machine A).toTM (packet A y).cfg t
def cells (t : ℕ) (y : Qualified A) := viewCell (atTime A t y)

def present (t : ℕ) (m : Meta (machine A).toTM.Q) (y : Qualified A) :=
  U y ∧ (machine A).toTM.reachesIn t (packet A y).cfg (atTime A t y) ∧
    m=viewMeta (atTime A t y)

def havePair : LocalInv 2 (machine A).toTM.Q :=
  fun t m a v => ∃ y, present A U t m y ∧ ∀ i, cells A t y (a i)=v i

def pairwise (t : ℕ) (m : Meta (machine A).toTM.Q) (a : Addr) (v : Old) :=
  ∀ i k : Slot, ∃ y, present A U t m y ∧
    cells A t y (extendAddr m a i)=v i ∧ cells A t y (extendAddr m a k)=v k

def together (t : ℕ) (m : Meta (machine A).toTM.Q) (a : Addr) (v : Old) :=
  ∃ y, present A U t m y ∧ ∀ i, cells A t y (extendAddr m a i)=v i

def mixed (t : ℕ) (m : Meta (machine A).toTM.Q) (a : Addr) (v : Old) :=
  Donors.Star (present A U t m) (cells A t) (extendAddr m a) v

variable {A U} {t : ℕ} {m : Meta (machine A).toTM.Q} {a : Addr} {v : Old}

theorem real {y : Qualified A} {r : Ink} (p : U y)
    (h : ActualTraceInv (machine A).toTM (packet A y).cfg t m a r) :
    havePair A U t m a r := by
  obtain ⟨f,hit,header,value⟩ := h
  have path := (probeExact_iff _ _ _ _).mp hit
  have eq : atTime A t y=f := Elevator.Third.sim (machine A).toTM path
  refine ⟨y,⟨p,by rw [eq];exact path,header.trans (congrArg viewMeta eq.symm)⟩,?_⟩
  intro i;rw [cells,eq];exact (value i).symm

theorem actual {r : Ink} (h : havePair A U t m a r) :
    ∃ y, U y ∧ ActualTraceInv (machine A).toTM (packet A y).cfg t m a r := by
  obtain ⟨y,⟨p,g,b⟩,v⟩ := h
  exact ⟨y,p,_,(probeExact_iff _ _ _ _).mpr g,b,fun i => (v i).symm⟩

theorem visits (all : ∀ f : Fin 2 → Slot, StrictMono (fun i => rowIndex (f i)) →
    Function.Injective (fun i => extendAddr m a (f i)) →
      havePair A U t m (fun i => extendAddr m a (f i)) (fun i => v (f i)))
    (sane : Consistent (extendAddr m a) v) :
    pairwise A U t m a v := by
  let loc := extendAddr m a
  have index : Function.Injective (rowIndex (k:=2)) := by
    intro i k
    fin_cases i <;> fin_cases k <;> decide
  have ordered (i k : Slot) (l : rowIndex i<rowIndex k) (d : loc i≠loc k) :
      ∃ y, present A U t m y ∧ cells A t y (loc i)=v i ∧ cells A t y (loc k)=v k := by
    let p := Tickets.two i k
    have order : StrictMono (fun z => rowIndex (p z)) := by
      intro x y b
      fin_cases x <;> fin_cases y <;> first | exact l | exact False.elim (by revert b;decide)
    have inj : Function.Injective (fun z => loc (p z)) := by
      intro r s e
      fin_cases r <;> fin_cases s
      · rfl
      · exact (d e).elim
      · exact (d e.symm).elim
      rfl
    obtain ⟨y,h,u⟩ := all p order inj
    exact ⟨y,h,u 0,u 1⟩
  have different (i k : Slot) (d : loc i≠loc k) :
      ∃ y, present A U t m y ∧ cells A t y (loc i)=v i ∧ cells A t y (loc k)=v k := by
    rcases lt_or_gt_of_ne (show rowIndex i≠rowIndex k from fun g => d (congrArg loc (index g))) with l|l
    · exact ordered i k l d
    obtain ⟨y,h,b,c⟩ := ordered k i l d.symm
    exact ⟨y,h,c,b⟩
  intro i k
  by_cases d : loc i=loc k
  · have other : ∃ j, loc i≠loc j := by
      by_cases g : loc i=loc (.inr true)
      · exact ⟨.inr false,fun p => (by
          have u : Writable.out m.outHead=Writable.work m.workHead := g.symm.trans p
          contradiction)⟩
      exact ⟨.inr true,g⟩
    obtain ⟨j,n⟩ := other
    obtain ⟨y,u,z,_⟩ := different i j n
    exact ⟨y,u,z,(congrArg (cells A t y) d.symm).trans (z.trans (sane _ _ d))⟩
  exact different i k d

theorem incompatible (sane : Consistent (extendAddr m a) v)
    (pairs : pairwise A U t m a v) (none : ¬together A U t m a v) :
    mixed A U t m a v :=
  Donors.star _ _ _ _ sane pairs none

theorem at_most_two {y z : Qualified A} (few : ∀ p, U p → p=y ∨ p=z)
    (sane : Consistent (extendAddr m a) v) (pairs : pairwise A U t m a v) :
    together A U t m a v :=
  Donors.two _ _ _ _ sane pairs ⟨y,z,fun p h => few p h.1⟩

end
end CoastlineQ.Own.Witnesses
#print axioms CoastlineQ.Own.Witnesses.visits
#print axioms CoastlineQ.Own.Witnesses.incompatible
#print axioms CoastlineQ.Own.Witnesses.at_most_two
