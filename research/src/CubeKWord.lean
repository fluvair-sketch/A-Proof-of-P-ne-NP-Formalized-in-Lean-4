import FWKernelTwist
import CubeNormal
import CubeReserve

/-! The physical readout at one supplied candidate. All columns keep
their original orientation. In the single-row embedding the twelve-bit
word recovers all eight checking results, not just total parity. -/
namespace KnotRoundTrip.Next.Saturation.Drop
open Weave.OddCube Weave.Cauchy
open Weave.SharedFaces (all8)
open FinalWeave.Kernel Feedback.Native
open scoped Classical
noncomputable section

abbrev output := SecondExchange.total K15Code.f
abbrev Tests := Corner → W

def bits (p c : W) (t : Tests) : Filling := fun j => decide (demand p c (t j))
def grid (p c : W) (t : Tests) := single (bits p c t)
def good : Panel := single (fun _ => true)
def defect (a : Corner) : Panel := single (fun j => j != a)

theorem literal (p c : W) (t : Tests) :
    reading p c t=output (grid p c t) := rfl

theorem sparse (v : Filling) : output (single v)=CauchyDrop.kernel K15Code.f v := by
  have zero : CauchyDrop.kernel K15Code.f (fun _ => false)=0 := by
    rw [CauchyDrop.kernel,conv_const]
    simp only [Bool.and_false];rfl
  have rows (i : Corner) : single v i=if i=origin then v else (fun _ => false) := by
    funext j
    by_cases k : i=origin <;> simp [single,k]
  simp [output,SecondExchange.total,all8,rows,origin,zero]

theorem recover (v u : Filling) : output (single v)=output (single u) ↔ v=u := by
  rw [sparse,sparse]
  exact CauchyDrop.anchor SecondExchange.odd_k15 v u

theorem exact (p c c' : W) (t t' : Tests) :
    reading p c t=reading p c' t' ↔
      ∀ j, (demand p c (t j) ↔ demand p c' (t' j)) := by
  rw [literal,literal,grid,grid,recover,funext_iff]
  exact forall_congr' fun j => by rw [Bool.eq_iff_iff];simp only [bits,decide_eq_true_iff]

theorem same_row (p c : W) (t : Tests) {f : W → W}
    (law : Aliases.faithful p f) :
    grid p c (f ∘ t)=grid p c t ∧ reading p c (f ∘ t)=reading p c t := by
  have e : bits p c (f ∘ t)=bits p c t := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [bits,Function.comp_apply,decide_eq_true_iff]
    exact (law _).2 c
  have a := congrArg single e
  exact ⟨a,congrArg output a⟩

theorem clear_word : output good=1 :=
  (single_test _).mpr fun _ => rfl

theorem different (a : Corner) : output (defect a)≠1 := by
  intro e
  have k := (single_test _).mp e a
  exact (bne_iff_ne.mp k) rfl

theorem address : Function.Injective (fun a => output (defect a)) := by
  intro x y e
  have v := congrFun ((recover _ _).mp e) x
  by_contra ne
  simp [ne] at v

theorem single_flip (a : Corner) :
    defect a=overlay good (pulse (origin,a)) := by
  funext i j
  by_cases u : i=origin <;> by_cases v : j=a <;>
    simp [defect,single,overlay,good,pulse,u,v,bitXor]

theorem cost_one (a : Corner) : charge (defect a)=true := by
  rw [single_flip,linear,toggle,neutral clear_word]
  rfl

theorem pristine (p c : W) (t : Tests) :
    grid p c t=good ↔ ∀ j, demand p c (t j) := by
  constructor
  · intro e j
    have h := congrFun (congrFun e origin) j
    simpa only [grid,good,single,ite_true,bits,decide_eq_true_eq] using h
  intro all
  exact congrArg single (funext fun j => decide_eq_true (all j))

theorem missing (p c : W) (t : Tests) (a : Corner)
    (h : ∀ j, ¬demand p c (t j) ↔ j=a) : grid p c t=defect a := by
  unfold grid defect
  apply congrArg single
  funext j
  rw [Bool.eq_iff_iff,bits,decide_eq_true_eq,bne_iff_ne]
  exact not_not.symm.trans (not_congr (h j))

end
end KnotRoundTrip.Next.Saturation.Drop
