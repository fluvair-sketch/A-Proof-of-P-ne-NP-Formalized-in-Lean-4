import ReturnBase

/-! The receipt, both literal SAT routes, every cell of both K15
panels and their joint rows are compared on the actual public words. -/
namespace Elevator.ReturnSample
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip SecondExchange
open BalancedBlock (pack)
open Ticket (stamp bits)
open Reverse (port seats place quiet)
open scoped Classical
noncomputable section
variable {G : W → W} {n h : ℕ}

def twice (w : W) := w.flatMap fun b => [b,b]
theorem twice_len (w : W) : (twice w).length=2*w.length := by
  have h := delimit_length w
  change (twice w++[false,true]).length=2*w.length+2 at h
  rw [List.length_append] at h
  simp only [List.length_cons,List.length_nil] at h
  omega
def lead (n : ℕ) (c : W) (a : Reverse.Slot) := c++seats a++twice (pre n)
def middle (w : World) := twice (pack (bits (stamp w)))
def last (n : ℕ) := twice (post n) ++ [false,true] ++
  List.replicate (2*((form n).encode.length+1-L n)) false

theorem spell (n : ℕ) (c : W) (a : Reverse.Slot) (w : World) :
    c++port (query n w) a = lead n c a ++ middle w ++ last n := by
  change c++(seats a ++ pair (p n w)
    (List.replicate (2*((form n).encode.length+1-(p n w).length)) false))=_
  rw [width]
  simp only [p,short,lead,middle,last,pair,delimit,twice,List.flatMap_append,List.append_assoc]

theorem cell_past (n h : ℕ) (wide : roomy n h) (x c : W) (len : c.length=8)
    (r : baseOK n (2*x.length+12+(1008*B n-14))) (a : Reverse.Slot) (u v : World) :
    Elevator.Context.past 2 h (x,c++port (query n u) a) (x,c++port (query n v) a) := by
  have size : (c++port (query n u) a).length=8+(1008*B n-14) := by
    rw [List.length_append,len,Reverse.port_width (Ticket.phase (named n u))]
    exact congrArg (8+·) (span n)
  rw [spell] at size
  rw [spell,spell]
  have hd : (lead n c a).length=10+2*B n := by
    simp only [lead,seats,List.length_append,len,List.length_cons,List.length_nil,twice_len,pre,List.length_replicate]
  have mid (w) : (middle w).length=24 := by
    rw [middle,twice_len,BalancedBlock.length];rfl
  exact window _ _ _ _ _ _ _ wide hd (mid u) (mid v) size r

theorem actual (g : StaticCompiler G) (wide : roomy n h) :
    quiet G 2 h (form n) (p n) := by
  intro u _ v _ a s
  obtain ⟨x,y⟩ := radii g n
  cases s with
  | receipt => exact cell_past n h wide _ Pinned.easy Pinned.easy_length y a u v
  | straight => exact cell_past n h wide _ Pinned.easy Pinned.easy_length x a u v
  | reverse =>
    exact cell_past n h wide _ (PanelFormula.candidate Pinned.switch) (PanelFormula.length_candidate _) x a u v

theorem row_record {G : W → W} (g : StaticCompiler G) (wide : roomy n h)
    {c : Weave.OddCube.Corner → W} (hc : Static.template c)
    (a : Reverse.Slot) (u v : World) :
    let y := G (form n).encode
    let row := fun w => Static.rows c (port (query n w) a)
    Thread.record 2 y (row u)=Thread.record 2 y (row v) := by
  let y := G (form n).encode
  let x := pairFst y
  let b := fun w => port (query n w) a
  have len (w) : (b w).length=Shores.span (form n).encode :=
    Reverse.port_width (Ticket.phase (named n w)) a
  have e (i : Weave.OddCube.Corner) : view 2 (x,c i++b u)=view 2 (x,c i++b v) := by
    have pair := cell_past n h wide x (c i) (hc.1 i) (radii g n).1 a u v [] (Nat.zero_le _)
    simp only [Elevator.Context.plus,List.append_nil] at pair
    exact congrArg Prod.fst pair
  dsimp only [Thread.record]
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · obtain ⟨φ,r⟩ := g.2 (form n).encode
    rw [r,Static.base_pack]
    exact Static.common_rows hc hc φ _ _ _ (len u) (len v) i i
  · change view 2 (x,Static.rows c (b u) i j)=view 2 (x,Static.rows c (b v) i j)
    exact e _

theorem see_of {y a b : W} (p : Thread.record 2 y (Static.main a)=Thread.record 2 y (Static.main b))
    (q : Thread.record 2 y (Static.other a)=Thread.record 2 y (Static.other b)) :
    Thread.see 2 y a=Thread.see 2 y b :=
  Prod.ext rfl (Prod.ext p q)

set_option maxHeartbeats 600000 in
theorem whole (g : StaticCompiler G) (wide : roomy n h) (a : Reverse.Slot) (u v : World) :
    let y := G (form n).encode
    Thread.see 2 y (port (query n u) a)=Thread.see 2 y (port (query n v) a) :=
  see_of (row_record g wide Static.first a u v) (row_record g wide Static.second a u v)

end
end Elevator.ReturnSample
#print axioms Elevator.ReturnSample.actual
#print axioms Elevator.ReturnSample.row_record
#print axioms Elevator.ReturnSample.whole
