import VHard
import VRead

/-! Determine the full twelve-bit scalar. The zero case uses the
eight actual routed rows, not the negation of equality to one. -/
namespace KnotRoundTrip.Next.Batch
open Complexity BarrierRoundTrip SecondExchange
open Weave.OddCube (Corner add origin)
open Ports (Bits)
open scoped Classical
noncomputable section
variable {L : Language} {g : Bits → Bits}

theorem actual (p : Prints L g) (z : Bits) (b : Bool) :
    k15 g z b=if token z b∈L then 0 else 1 := by
  by_cases good : token z b∈L
  · rw [ite_eq_left good]
    have route := (p.linked z _ (p.right z b)).2.2.1
    have live := (p.relation z b).mpr good
    let G := fun i j : Corner => decide (add i j = origin ∨ add i j = Pinned.switch)
    have eq : truthRow (Static.base (g (key z))) (Static.main (token z b)) = G := by
      funext i j
      apply decide_eq_decide.mpr
      rw [route.1 i j,(Cut.corners i j).1,(Cut.corners i j).2,and_iff_left live]
    have same (u v : Bool) : G (u,v,true) = G (u,v,false) := by
      funext ⟨x,y,w⟩
      apply decide_eq_decide.mpr
      cases u <;> cases v <;> cases x <;> cases y <;> cases w <;> decide
    rw [k15,Static.value,eq]
    simp only [total,Weave.SharedFaces.all8,List.foldr_cons,List.foldr_nil,same,
      ←BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  rw [ite_eq_right good]
  exact (read_k15 p z b).mpr good

theorem exactly_one (p : Prints L g) {z : Bits} {b : Bool}
    (h : LiveFork.Forced (query g z) b) :
    k15 g z b=0 ∧ k15 g z (!b)=1 := by
  have v := (forced p z b).mp h
  rw [actual p,actual p,v,v]
  cases b <;> simp

theorem from_pair (p : Prints L g) {z : Bits} {b : Bool}
    (a : k15 g z b=0) (c : k15 g z (!b)=1) :
    LiveFork.Forced (query g z) b := by
  have t : token z b∈L := by
    by_contra h
    have e := (read_k15 p _ _).mpr h
    exact (by decide : (0:BitVec 12)≠1) (a.symm.trans e)
  have n := (read_k15 p z (!b)).mp c
  apply (forced p _ _).mpr
  intro i
  by_cases eq : i=b
  · subst i;exact iff_of_true t rfl
  have ne : i=(!b) := (by decide : ∀ i b : Bool, i≠b → i=(!b)) _ _ eq
  exact iff_of_false (by rw [ne];exact n) eq
end
end KnotRoundTrip.Next.Batch
