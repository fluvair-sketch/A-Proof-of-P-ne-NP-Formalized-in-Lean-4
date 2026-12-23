import VLProgramRows
import VLCommutator

/-!
One joint, three-slice price, with no separate-error assumption. A
fixed program may output arbitrary words. There is no need to compute
the true permutation when generating a requested entry. This table
is a new tensor and is not the identity matrix of the original Joint.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open Shores (span)
variable {x : Word} {f : Word → Word}

abbrev Guard (x : Word) := Fin (6*2^(3*span x))
abbrev Wire (x : Word) := Port (Guard x) (SlotX x)
def power (x : Word) := 3*(span x+1)
def baseCost (x : Word) := 2^power x
def precision (x : Word) := 4*power x + 9
def panel (f : Word → Word) (x : Word) : Tensor (Wire x) Pencil.Tri :=
  Pencil.encode (Guard x) (errors f x)

theorem area (x : Word) : Fintype.card (Wire x)=baseCost x := by
  simp only [Wire,Guard,Port,SlotX,PNP.Replay.Slot,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,baseCost,power]
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  ring

theorem enough (n : ℕ) : Pencil.Safe (2^n) (4*n+9) := by
  unfold Pencil.Safe
  rw [mul_pow,← mul_assoc,← pow_mul,pow_add 2 (4*n) 9,mul_comm n 4]
  rw [mul_comm (2^(4*n)) (2^9)]
  exact Nat.mul_le_mul_right _ (by decide)

theorem sufficient (x : Word) : Pencil.Safe (Fintype.card (Wire x)) (precision x) := by
  rw [area];exact enough _

theorem local_panel {a w : Word} (f : Word → Word) (ha : a.length=span x) (hw : w.length=span x)
    (s t : Bool) :
    (panel f x Pencil.c-panel f x Pencil.a)
      (.inr (name x a,s)) (.inr (name x w,t)) =
    let d := indicator (Prow x (f (pair x a)) w)-indicator (H x a w)
    if t then -d else d := by
  unfold panel
  rw [(Pencil.marks _).2.2,Pencil.twist,Matrix.of_apply]
  simp only [charged_entries f ha hw]

theorem exact_program (f : Word → Word) (x : Word) :
    (panel f x Pencil.c).rank=baseCost x ∧
    IsLeast {m | Width (panel f x) m} (baseCost x+debt f x) ∧
    IsLeast {m | Pay (panel f x) (precision x) m} (precision x*(baseCost x+debt f x)) := by
  have h := Pencil.exact_ranks (D:=Guard x) (program_dual f x) (thin_errors f x)
  have p := h.2 _ (sufficient x)
  rw [← area]
  exact ⟨(Pencil.unipotent _).2,h.1,p⟩

theorem affordable (f : Word → Word) (x : Word) :
    Pay (panel f x) (precision x) (precision x * baseCost x) ↔ debt f x=0 := by
  have h := (exact_program f x).2.2
  constructor
  · intro cheap
    have le := Nat.le_of_mul_le_mul_left (h.2 cheap) (show 0 < precision x by unfold precision;omega)
    omega
  · intro z
    have p := h.1
    rwa [z,add_zero] at p

/-- An explicit further charge of one dimension, without requiring that
the optimum is known to a compiler. -/
def Pressure : Prop :=
  ∀ f ∈ FP, ∃ x, ∀ u : Joint (panel f x), u.precise (precision x) →
    precision x*(baseCost x+1) ≤ u.cost (precision x)

theorem pressure_iff : Pressure ↔ P≠NP := by
  constructor
  · intro bad eq
    obtain ⟨f,hf,ok⟩ := viable.mpr eq
    obtain ⟨x,lo⟩ := bad f hf
    obtain ⟨u,acc,c⟩ := (affordable f x).mpr (ok x)
    have h := Nat.le_of_mul_le_mul_left ((lo u acc).trans_eq c)
      (show 0<precision x by unfold precision;omega)
    omega
  · intro sep f hf
    have no : ¬∀ x, debt f x=0 := fun ok => sep (viable.mp ⟨f,hf,ok⟩)
    obtain ⟨x,err⟩ := not_forall.mp no
    refine ⟨x,fun u good => ?_⟩
    have floor := (exact_program f x).2.2.2 (show Pay (panel f x) (precision x)
      (u.cost (precision x)) from ⟨u,good,rfl⟩)
    exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)) floor

theorem target :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ Pressure) ∧
    ((∃ f ∈ FP, ∀ x, Pay (panel f x) (precision x) (precision x * baseCost x)) ↔ P=NP) ∧
    (∀ x, IsLeast {m | Pay (panel pairSnd x) (precision x) m}
      (precision x*(baseCost x+count x))) := by
  refine ⟨Positive.Lap.r1_strength.trans pressure_iff.symm,?_,fun x => ?_⟩
  · simp_rw [affordable]
    exact viable
  · rw [← copy_debt]
    exact (exact_program pairSnd x).2.2

end
end VerifierLift.Loop
