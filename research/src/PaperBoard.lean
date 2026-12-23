import PaperJoint

/-! Every legal profile has a canonical two-row representative in
the actual middle language. It does not contain the original rows.
Its expansion uses the existing generators with no source argument. -/
namespace Elevator.Paper
open Complexity Complexity.SAT Middle
open scoped Classical
noncomputable section

def print (p : Frame) := board p.1 (jobs (!p.2.2) [!p.2.1.1,false] [true,p.2.1.2])
def summary (w : W) := profile (state w) w
def compressAll (z : W) := print (whole z)

theorem size18 (p : Frame) : (print p).length=18 := by
  simp only [print,board,jobs,pair_length,wire,List.length_cons,List.length_nil]
theorem format (p : Frame) :
    state (print p)=p.1 ∧ mode (print p)=(!p.2.2) ∧ size (print p)=2 ∧
    taskAt (print p) 0=(!p.2.1.1,true) ∧ taskAt (print p) 1=(false,p.2.1.2) := by
  obtain ⟨x,y,z,t⟩ := parse p.1 (!p.2.2) [!p.2.1.1,false] [true,p.2.1.2]
  exact ⟨x,y,z,t 0,t 1⟩

theorem free_flag {p : Frame} (hp : Legal p) :
    flexible p.1 (!p.2.2) ↔ p.2.2=true := by
  constructor
  · rintro ⟨f,_⟩;simpa using f
  intro t
  have e := hp.2 t
  have ok (b) : allow p.1 b=true := hp.1 b (by rw [e];cases b <;> rfl)
  exact ⟨by rw [t];rfl,Prod.ext (ok false) (ok true)⟩

theorem block {A : State} (b : Bool) :
    ((!A.1,true)≠lost b ∧ (false,A.2)≠lost b) ↔ allow A b=true := by
  rcases A with ⟨x,y⟩
  revert x y b;decide

theorem keep {p : Frame} (ok : Legal p) (b : Bool) :
    viable (state (print p)) (print p) b ↔ allow p.2.1 b=true := by
  obtain ⟨s,d,n,r0,r1⟩ := format p
  rw [viable,s,n,d]
  constructor
  · rintro ⟨a,f⟩
    by_cases e : p.2.2=true
    · rw [ok.2 e];cases b <;> rfl
    apply (block _).mp
    have test (i) (lt : i<2) : taskAt (print p) i≠lost b :=
      ((policy _ _ _ _ a).mp (f i lt)).resolve_left (mt (free_flag ok).mp e)
    exact ⟨by rw [←r0];exact test 0 (by decide), by rw [←r1];exact test 1 (by decide)⟩
  · intro h
    refine ⟨ok.1 b h,fun i l => (policy _ _ _ _ (ok.1 b h)).mpr (.inr ?_)⟩
    have t := (block b).mpr h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [r0];exact t.1
    · rw [r1];exact t.2

theorem restore {p : Frame} (ok : Legal p) : summary (print p)=p := by
  have a := (format p).1
  have v (b) : allow (summary (print p)).2.1 b=allow p.2.1 b :=
    Bool.eq_iff_iff.mpr ((bits _ _ _).trans (keep ok b))
  refine Prod.ext a (Prod.ext (Prod.ext (v false) (v true)) (Bool.eq_iff_iff.mpr ?_))
  rw [summary,third,a,(format p).2.1]
  exact free_flag ok

theorem replay (z : W) : summary (compressAll z)=whole z :=
  restore (legal _ _)

theorem quotient (z w : W) : compressAll z=compressAll w ↔ same z w := by
  rw [←exact_observations]
  exact ⟨fun e => (replay z).symm.trans ((congrArg summary e).trans (replay w)),congrArg print⟩

theorem viaBoard (w : W) : asks w ↔ ∃ b, responds (summary w) b [] := by
  apply exists_congr
  intro b
  rw [summary,factor]
  simp only [List.not_mem_nil,false_implies,implies_true,and_true,viable,Paper.row,fits]

theorem truth (z : W) : z∈Middle.original ↔ compressAll z∈Middle.language := by
  change z∈Middle.original ↔ asks _
  rw [viaBoard,replay,Paper.original]
  exact exists_congr fun b => all_contexts _ _ _

theorem full (z : W) :
    let w := compressAll z
    w.length=18 ∧ (z∈Middle.original ↔ w∈Middle.language) ∧
    (z∈Middle.original ↔ rightBoard w∈ThreeSAT.language) ∧
    (∀ b, PNP.PrefixLanguage.Live (leftBoard w) [b] ↔ Left z b) ∧
    ∀ b xs, anchor z b xs ↔ responds (summary w) b xs := by
  intro w
  refine ⟨size18 _,truth _,(truth z).trans (answer _).symm,fun b => ?_,fun b xs => ?_⟩
  · rw [leftBoard,left_bit]
    exact (show allow (state (compressAll z)) b=true ↔ _ by
      rw [compressAll,(format _).1];exact permission z b)
  · rw [show summary w=whole z from replay z];exact all_contexts _ _ _

end
end Elevator.Paper
#print axioms Elevator.Paper.restore
#print axioms Elevator.Paper.quotient
#print axioms Elevator.Paper.full
