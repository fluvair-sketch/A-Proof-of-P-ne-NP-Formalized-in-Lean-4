import LiftTight
import MiddleExit

/-! Count disagreements on the *printed* optimal left and right
witnesses, not just on a hypothetical choice of slots. Two equal
columns force every printed row to a specific value. -/
namespace KnotRoundTrip.Next.LiftAnswers
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Elevator.Middle
open Shores (payload)
open scoped Classical
noncomputable section

def bulk (l : W) := question both false l l
def lamp (z : W) := payload (solve (emptyRows z))
def paper (z : W) := payload (solve z)
def line (z : W) (i : ℕ) : W := [Assignment.get (paper z) (i+1)]
def misses (z : W) := (Finset.range (size z)).filter fun i =>
  ¬ ∃ w, matchPlate (lamp z) (line z i) w

theorem left_live (l : W) : acceptsLeft both (lamp (bulk l)) := by
  have a : leftBoard (bulk l)=(left both).encode := by
    rw [leftBoard,bulk,question,board_state]
  have b := left_top (bulk l)
  rw [a] at b
  have t : acceptsLeft both [false] := lwrite rfl
  exact (Thread.answer b).2.mpr ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,t⟩)

theorem all_yes (l : W) : asks (bulk l) :=
  (per_row _ _ _).mpr ⟨⟨false,rfl⟩,fun _ _ => free _⟩

theorem printed (l : W) : ThreeSAT.Witness (rightBoard (bulk l)) (paper (bulk l)) :=
  (Thread.answer (selected _)).2.mpr ((answer _).mpr (all_yes _))

theorem forced_line (l : W) {i : ℕ} (p : i<l.length) :
    line (bulk l) i=[read l i] ∧
    acceptsRight both (request l l i) (line (bulk l) i) := by
  have inst := printed l
  obtain ⟨φ,c,_,v⟩ := inst.1
  have e : expand (bulk l)=φ := CNF.encode_injective c
  subst φ
  obtain ⟨s,m,n,f⟩ := parse both false l l
  have m' : mode (bulk l)=false := m
  have n' : size (bulk l)=l.length := n
  have f' : taskAt (bulk l) i=(read l i,read l i) := f i
  have h := ((formula _ _).mp v).2 i (n'.symm ▸ p)
  rw [index,m',ite_eq_right Bool.false_ne_true,f'] at h
  have eq := (by decide : ∀ b c : Bool, (b,b)≠lost c → c=b) _ _ h.2
  have a : line (bulk l) i=[read l i] := congrArg (fun b => [b]) eq
  refine ⟨a,?_⟩
  rw [a]
  exact rwrite (by cases read l i <;> rfl)
    (by unfold request; cases read l i <;> decide)

theorem discrepancy (l : W) :
    (misses (bulk l)).card=loss l l (lamp (bulk l)) := by
  rw [value (left_live l),misses,show size (bulk l)=l.length from
      (parse both false l l).2.2.1,times]
  apply congrArg Finset.card
  ext i
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro a
  rw [plate_exists,(forced_line l (Finset.mem_range.mp a)).1,agrees,request]
  change (¬phase (lamp (bulk l))=read l i) ↔ (read l i,read l i)=lost (phase (lamp (bulk l)))
  exact (by decide : ∀ b c : Bool, (¬b=c) ↔ (c,c)=lost b) _ _

theorem partition (l : W) : times l l (false,false)+times l l (true,true)=l.length := by
  have h := Finset.card_filter_add_card_filter_not (s:=Finset.range l.length)
    (p:=fun i => request l l i=(false,false))
  have e : (Finset.range l.length).filter (fun i => ¬request l l i=(false,false))=
      (Finset.range l.length).filter (fun i => request l l i=(true,true)) := by
    apply Finset.filter_congr
    intro i _;unfold request;cases read l i <;> decide
  rw [e,Finset.card_range] at h
  exact h

theorem exact_rows {l : W} {n : ℕ} (len : l.length=2*n)
    (balanced : Elevator.Middle.best l l=n) : (misses (bulk l)).card=n := by
  rw [discrepancy,value (left_live l)]
  have p := partition l
  unfold Elevator.Middle.best at balanced
  cases phase (lamp (bulk l)) <;> simp only [lost,Bool.not_false,Bool.not_true] <;> omega

end
end KnotRoundTrip.Next.LiftAnswers
