import SpotProgram
import SpotCross
import MiddlePlate

/-! Compare the K15 wire at the optimal certificate, the local
positive receipt and the topological exception on the SAME input.
The requested optional probe compares the zero section's switch bit
with that of the optimum. Altering a copy bit cannot affect it. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Thread (best Built Public)
open Register (Gate)
open Shores (payload)
open scoped Classical
noncomputable section

def wire (a : W) := Assignment.get a 2
def k15 (a : W) (v : K15Board.W) := K15Board.cut false (wire a) (wire a) v
def choose (f : W → W) : Gate := fun z a => decide (a=f z)
def exactTask (z : W) := emit true z

theorem unchanged_wire (s : Bool) (a : W) : wire (turn s a)=wire a := by
  rw [wire,agree,above _ _ le_rfl];rfl
theorem transparent (s : Bool) (a : W) : k15 (turn s a)=k15 a := by
  funext v;rw [k15,k15,unchanged_wire]

theorem zero_wire (z w : W) : wire (liftWord z w)=false := by
  rw [wire,prepended];exact clean _ _
theorem copy_ok (w : W) : (∃ v, k15 w v) ↔ wire w=false := by
  refine ⟨fun ⟨_,h⟩ => (K15Board.through h).1.symm,?_⟩
  intro t
  exact ((K15Board.copier false (wire w) (wire w)).mpr ⟨t.symm,rfl⟩).exists

theorem seen {z a : W} (h : asks z) (p : best (exactTask z) a) :
    (¬∃ v, k15 (payload a) v) ↔ exceptional true z 0 := by
  have side := (Thread.answer p).1.mpr ((answer true z).mpr h)
  have q := flag p
  rw [and_iff_right side] at q
  rw [copy_ok,identified,and_iff_right rfl,←q,wire]
  cases Assignment.get (payload a) 2 <;> decide

theorem public_choice {f : W → W} (p : f∈FP) : Public (choose f) :=
  (Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP p)).of_iff
    fun _ => decide_eq_true_iff.symm

theorem optimal {g f : W → W} (b : ∀ x, Built x (g x)) {z : W}
    (p : best (exactTask z) (f z)) :
    let x := exactTask z
    Plain.sound x (g x) (choose f z) ∧ Plain.price x (g x) (choose f z)=1 ∧
    Register.exactSecond x (g x) (choose f z) := by
  let x := exactTask z
  have m : Plain.matching x (g x) (choose f z) := by
    intro a _
    rw [choose,Thread.marked]
    exact decide_eq_decide.mpr ((Thread.singleton (b x) ((Thread.missing (b x) _).mpr p) a).symm)
  have r := (Plain.tight (b x) _).mpr m
  exact ⟨r.1,r.2,(Register.characterization _ _ _).mpr m⟩

end
end KnotRoundTrip.Next.Spot
