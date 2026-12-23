import HubBoard
import XCrown
import NAddress

/-! The middle program may know the entire word m, its decision
problem L and both fixed board generators. It need not read any
completed board to compute either maximum. -/
namespace KnotRoundTrip.Next.Hub
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best Public Built)
open Register (Gate)
open scoped Classical
noncomputable section
variable {L : Language} {m : W}

def paper (m : W) (b : Bool) := b :: List.replicate (size m) true
def addr (m : W) (b : Bool) := Shape.encode (2*size m+6) (paper m b)
def win (L : Language) (m : W) (s : Bool) :=
  if m∈L then addr m s else List.replicate (2*size m+6) false

theorem length_addr (m : W) (b : Bool) : (addr m b).length=2*size m+6 :=
  Shape.length (by rw [paper,List.length_cons,List.length_replicate];omega)

theorem spans (L : Language) (m : W) (s : Bool) : Shores.span (board L m s)=2*size m+6 := by
  rw [Shores.span,length]

theorem read (m : W) (b : Bool) :
    Assignment.get (Shores.payload (addr m b)) 0=b := by
  rw [addr,Shape.decoded];rfl
theorem distinct (m : W) : addr m false≠addr m true := by
  intro q
  have h := read m false
  rw [q,read] at h;contradiction

theorem free (yes : m∈L) (s b : Bool) :
    ThreeSAT.Witness (board L m s) (paper m b) ↔ (b=true → s=true) := by
  have p : Assignment.get (paper m b) 1=true := by
    simp [paper,size,Assignment.get]
  rw [witness]
  have len : (paper m b).length≤size m+1 := by simp [paper]
  rw [and_iff_right len,and_iff_right yes,and_iff_right p];rfl

theorem eligible (yes : m∈L) (s b : Bool) :
    candidate (board L m s) (addr m b) ↔ (b=true → s=true) := by
  constructor
  · intro p
    have v : Shores.side (addr m b)=true := rfl
    have live := p.2.resolve_left fun e => by
      rw [e,Shores.repeated_side] at v;contradiction
    have w := live.2
    rw [Thread.verifies,addr,Shape.decoded] at w
    exact (free yes _ _).mp w
  intro e
  have p := Shape.accepted ((free yes s b).mpr e)
  rw [spans] at p;exact p

theorem actual (yes : m∈L) (s : Bool) : best (board L m s) (addr m s) := by
  let f : Fan.Block 1 := fun _ => s
  have e : Fan.fill f (size m)=paper m s := rfl
  have q : addr m s=Fan.column f (size m) := by
    rw [addr,Fan.column,e,show 2*size m+6=2*(1+size m)+4 by omega]
  rw [q]
  apply Fan.largest
  · rw [length];omega
  · rw [e];exact (free yes _ _).mpr id
  intro w h
  obtain ⟨_,_,pos,t⟩ := (witness _ _ _ _).mp h
  have len : 1≤w.length := by
    by_contra! l
    rw [Assignment.get_of_length_le l.le] at pos;contradiction
  left;refine ⟨len,fun i _ bit => ?_⟩
  have z : i.val=0 := by omega
  rw [z] at bit;exact t bit

theorem peak (L : Language) (m : W) (s : Bool) : best (board L m s) (win L m s) := by
  by_cases t : m∈L
  · rw [win,ite_eq_left t];exact actual t _
  have e := Thread.zero_case (mt (same_answer L m s).mp t)
  rw [Shores.repeated,spans] at e
  rw [win,ite_eq_right t];exact e

theorem in_middle (yes : m∈L) :
    addr m false<addr m true ∧
    candidate (board L m false) (addr m false) ∧
    candidate (board L m true) (addr m false) ∧
    candidate (board L m true) (addr m true) ∧
    ¬candidate (board L m false) (addr m true) := by
  have c := (eligible yes true false).mpr (by decide)
  exact ⟨lt_of_le_of_ne ((actual yes true).2 _ c) (distinct m),(actual yes false).1,c,
    (actual yes true).1,mt (eligible yes false true).mp (by decide)⟩

theorem size_fp : UnaryFn size :=
  ((UnaryFn.const 28).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 82)
theorem paper_fp (b : Bool) : (fun m => paper m b)∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [b]) (size_fp.replicate_mem_FP true)
theorem addr_fp (b : Bool) : (fun m => addr m b)∈FP := by
  have r := Carrier.address_fp (size_fp.replicate_mem_FP true) (paper_fp b)
  refine mem_FP_of_eq r (fun m => ?_)
  rw [Shores.span,List.length_replicate];rfl

theorem win_fp (p : L∈P) (s : Bool) : (fun m => win L m s)∈FP := by
  have d : FPPred (fun m => m∈L) := exists_decisionFn_of_mem_P p
  have len := ((UnaryFn.const 2).mul size_fp).add (UnaryFn.const 6)
  exact d.ite_mem_FP (addr_fp s) (len.replicate_mem_FP false)
end
end KnotRoundTrip.Next.Hub
