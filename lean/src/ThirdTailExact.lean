import ThirdTailBound
import ThirdMobius

/-! Exact failure of joint preservation on the whole fixed-width
domain. At the first decisive read, History and Current each have
a legal opposite answer. No such answer meets their intersection. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {n j : ℕ} {M : TM n} {f : CNF}

theorem base_regular (f : CNF) : regular (base f) := by
  refine ⟨?_,fun a e => (Screen.table true f e).1⟩
  rw [widthTwo,base,Screen.board,Static.pack,pairSnd_pair];rfl
theorem alt_regular (f : CNF) : regular (other f) := by
  refine ⟨?_,fun _ e => preserved f e⟩
  rw [widthTwo,other,pairWord,pairSnd_pair];rfl

theorem beyond (f : CNF) : 696<cut f := by
  have q : 378≤(π0 f).encode.length := by
    rw [π0,Pinned.exact3,Screen.strip,CNF.encode_append,List.length_append,front_length]
    omega
  rw [cut,cursor,segment,doubleBits_length,List.length_append,tag_length]
  omega

theorem closed_no (sat : f.Satisfiable) : base f∉Circuit.closed :=
  fun e => (Screen.language _ _).mp e ⟨rfl,sat⟩

theorem other_rival (sat : f.Satisfiable) :
    Depth.opp regular Circuit.closed (base f) (other f) :=
  ⟨alt_regular f,(bounds f).2.1,fun e => closed_no sat (e.mpr (yes f))⟩

theorem threshold (sat : f.Satisfiable) :
    Depth.depth regular Circuit.closed (base f) = cut f := by
  have block : Depth.resolved regular Circuit.closed (base f) (cut f) := by
    rintro y ⟨h,l,diff⟩ a
    exact diff (iff_of_false (closed_no sat) (cutoff sat h.1 l a))
  have atLeast : cut f-1 < Depth.depth regular Circuit.closed (base f) := by
    apply (Depth.criterion _ _ _ _).mp
    have z := beyond f
    rw [show cut f-1+1=cut f by omega]
    exact ⟨_,other_rival sat,(bounds f).2.2.1⟩
  exact le_antisymm (Nat.find_min' _ block) (by omega)

def earlierBoard (f : CNF) := Screen.board false f

theorem before_rival (sat : f.Satisfiable) :
    Depth.opp regular Circuit.closed (base f) (earlierBoard f) := by
  have yes : earlierBoard f∈Circuit.closed :=
    (Screen.language false f).mpr (by simp)
  refine ⟨⟨?_,fun _ e => (Screen.table _ _ e).1⟩,Screen.same_size f,
    fun h => closed_no sat (h.mpr yes)⟩
  rw [widthTwo,earlierBoard,Screen.board,Static.pack,pairSnd_pair];rfl

theorem last_cell (f : CNF) :
    tape (base f) (cut f)=tape (earlierBoard f) (cut f) := by
  have wide := beyond f
  cases e : cut f with
  | zero => omega
  | succ i =>
    have out : ¬Screen.zone (Int.ofNat (i+1)) := by
      rw [show Int.ofNat (i+1)=(i:ℤ)+1 by rfl]
      unfold Screen.zone
      omega
    have same := not_not.mp (mt (Screen.coordinates f i).mp out)
    rw [base,earlierBoard,tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,
      List.getElem?_map,List.getElem?_map,same]

theorem last_pair (sat : f.Satisfiable) (arr : arrival M (base f) (cut f) j) :
    (∃ y, Depth.opp regular Circuit.closed (base f) y ∧ current M (base f) y j) ∧
    (∃ y, Depth.opp regular Circuit.closed (base f) y ∧ samePast M (base f) y j) ∧
    ¬Depth.net regular Circuit.closed (base f) M j := by
  refine ⟨⟨_,before_rival sat,?_⟩,⟨_,other_rival sat,
    (same_arrival arr (bounds f).2.2.1).1⟩,?_⟩
  · rw [current,arr.1];exact last_cell f
  · rw [Depth.at_gate _ _ _ _ arr,threshold sat];exact lt_irrefl _

theorem phase (sat : f.Satisfiable) (a : Bits) (len : a.length=2) :
    internal (base f) a ∧ escapes (base f) a ∧ Circuit.completeAt (other f) a := by
  obtain ⟨v,h,z,_⟩ := Screen.table true f len
  have bad : ¬Circuit.completeAt (base f) a := fun e => z.mp e ⟨rfl,sat⟩
  refine ⟨⟨v,Circuit.hidden v bad⟩,fun G g => ?_,stable _ len⟩
  refine ⟨fun _ c => (Circuit.local_split g c v).mpr bad,Circuit.per_site g v,fun d ok b => ?_⟩
  obtain ⟨hz,hu,_,_,l,r,p⟩ := Circuit.cross_obligation g v (h.mpr ⟨rfl,sat⟩) d ok b
  rw [hz,hu] at p
  exact ⟨hz,hu,l,r,p⟩

theorem exact_size (sat : f.Satisfiable) :
    Depth.depth regular Circuit.closed (base f) = (base f).length-63 := by
  rw [threshold sat,(bounds f).1,Nat.add_sub_cancel]

theorem actual_example :
    Depth.depth regular Circuit.closed anchor=3945 := by
  have a := exact_size ((Paper.Panel.sat true).mpr rfl)
  change Depth.depth regular Circuit.closed anchor = anchor.length-63 at a
  rw [anchor,length] at a
  exact a

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.last_pair
#print axioms Elevator.Third.Tail.phase
#print axioms Elevator.Third.Tail.exact_size
#print axioms Elevator.Third.Tail.actual_example
