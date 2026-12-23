import FWSquareExtra

/-! Two observation models on the very same candidate family. We even
    grant the whole family of matrices, not just the amounts charged.
    Looking at a candidate-dependent location is a separate operation. -/
namespace FinalWeave.SourceView
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Weaving (Supply)
open PNP.Replay (Slot Run Square)
open Pairs (Input)
open SquareMask (Idx Cell index probe credit)
open scoped Classical
noncomputable section

variable {E h b a j l n : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} {p : Bits} {R : Bits → Bits}
    {α β : Type}

abbrev View (E : ℕ) := Refund.Bank E ×
  ((Finset (Slot E)) → Bool → Run E × Square E × Square E)

def view (s : Supply) (P : Pairs p n) (f : Slot E → Input n) (R : Bits → Bits) (c : Bits) :
    View E :=
  let z := R (Complexity.pair p c)
  (Refund.initial s P z f,fun S dir =>
    (Press.replay s P z f S dir,Press.sectionPlane s P z f S dir,credit S))

theorem common (s : Supply) (P : Pairs p n) (f : Slot E → Input n)
    (inj : Function.Injective f) (src : Press.SourceTest R) (valid : p∈Shore.dom)
    {c d : Bits} (first : ¬Crossing.Full p c) (second : ¬Crossing.Full p d) :
    view s P f R c=view s P f R d := by
  have one := (Press.source_iff src valid).mpr first
  have two := (Press.source_iff src valid).mpr second
  apply Prod.ext
  · simp only [view,Refund.initial,Refund.before s P _ f inj,one,two,ite_true,
      Refund.start_positive s P _ f inj one,Refund.start_positive s P _ f inj two]
  funext S dir
  simp only [view,LastStep.same_run s P f inj one two S dir dir,
    Press.observed s P _ f S dir inj one,Press.observed s P _ f S dir inj two]

def Solves (target : Idx E → Bits) (obs : Idx E → α) (b : ℕ) :=
  ∃ (tag : Idx E → Input b) (read : α → Input b → Bits),
    ∀ x, read (obs x) (tag x)=target x

theorem read_iff {target : Idx E → Bits} (distinct : Function.Injective target)
    (obs : Idx E → α) (b : ℕ) :
    Solves target obs b ↔ SquareInfo.Recover obs b := by
  constructor
  · rintro ⟨tag,read,yes⟩
    let un := Function.extend target id (fun _ => (⟨0,by positivity⟩ : Idx E))
    refine ⟨tag,fun z w => un (read z w),fun x => ?_⟩
    change un (read (obs x) (tag x)) = x
    rw [yes]
    exact distinct.extend_apply _ _ x
  rintro ⟨tag,read,yes⟩
  exact ⟨tag,fun z w => target (read z w),fun x => congrArg target (yes x)⟩

theorem common_price {target : Idx E → Bits} (distinct : Function.Injective target)
    {obs : Idx E → α} (same : ∀ x y, obs x = obs y) (b : ℕ) :
    Solves target obs b ↔ 2*E≤b := by
  rw [read_iff distinct,SquareInfo.exact (by positivity)]
  constructor
  · intro h
    let x : Idx E := ⟨0,by positivity⟩
    have top : SquareInfo.fibre obs (obs x)=Finset.univ :=
      Finset.eq_univ_of_forall fun i => (SquareInfo.inside ..).mpr (same i x)
    have cap := h (obs x)
    rw [top,Finset.card_univ,Fintype.card_fin,←pow_mul,Nat.mul_comm E 2] at cap
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap
  intro room y
  apply le_trans (Finset.card_le_univ _)
  rw [Fintype.card_fin,←pow_mul,Nat.mul_comm E 2]
  exact Nat.pow_le_pow_right (by decide) room

def Extra (target : Idx E → Bits) (obs : Idx E → α) (hist : Idx E → β) (b : ℕ) :=
  Solves target (fun x => (obs x,hist x)) b

theorem erase_common {obs : Idx E → α} (same : ∀ x y, obs x = obs y)
    (target : Idx E → Bits) (hist : Idx E → β) :
    Extra target obs hist b ↔ Solves target hist b := by
  constructor
  · rintro ⟨tag,read,yes⟩
    let x : Idx E := ⟨0,by positivity⟩
    exact ⟨tag,fun z w => read (obs x,z) w,fun i => by rw [same x i];exact yes i⟩
  rintro ⟨tag,read,yes⟩
  exact ⟨tag,fun z w => read z.2 w,yes⟩

def Cuts (rec : Record q A l B) (target : Idx E → Bits) (obs : Idx E → α) (h b : ℕ) :=
  ∃ (ask : ∀ k : Fin h, Input k.val → ℕ) (hist : Idx E → Input h),
    (∀ x k, hist x k = probe rec (index E x)
      (ask k (fun u => hist x (Fin.castLE k.isLt.le u)))) ∧
    Extra target obs hist b

theorem cut_price (rec : Record q A l B) (wide : 0<E) (few : a≤E)
    {target : Idx E → Bits} (distinct : Function.Injective target)
    {obs : Idx E → α} (same : ∀ x y, obs x = obs y) (b : ℕ) :
    Cuts rec target obs (2^a-1) b ↔ 2*E-a≤b := by
  rw [←SquareMask.sharp rec wide few]
  simp only [Cuts,SquareMask.protocol,erase_common same,read_iff distinct]

/-- Quantify any additional selector or side information sufficient
    for the cut answers, even if querying is not charged. -/
theorem side_cost (few : a≤E) {target : Idx E → Bits}
    (distinct : Function.Injective target)
    {obs : Idx E → α} (same : ∀ x y, obs x = obs y)
    {hint : Idx E → β} (good : Extra target obs hint (2*E-a)) :
    2^a ≤ (Finset.univ.image hint).card := by
  have yes := (read_iff distinct hint _).mp ((erase_common same _ _).mp good)
  have h := SquareInfo.total yes
  have eq : (2^E)^2=2^a*2^(2*E-a) := by
    rw [←pow_mul,←pow_add,show a+(2*E-a)=E*2 by omega]
  exact Nat.le_of_mul_le_mul_right (eq.symm.trans_le h) (Nat.two_pow_pos _)

theorem cannot_factor (pos : 0<a) (few : a≤E)
    {target : Idx E → Bits} (distinct : Function.Injective target)
    {obs : Idx E → α} (same : ∀ x y, obs x = obs y)
    (derive : α → β) :
    ¬Extra target obs (derive ∘ obs) (2*E-a) := by
  intro works
  have flat (x y) : (obs x,(derive ∘ obs) x)=(obs y,(derive ∘ obs) y) := by
    simp only [Function.comp_apply,same x y]
  have le := (common_price distinct (obs:=fun x => (obs x,(derive ∘ obs) x)) flat _).mp works
  omega

end
end FinalWeave.SourceView
#print axioms FinalWeave.SourceView.common
#print axioms FinalWeave.SourceView.read_iff
#print axioms FinalWeave.SourceView.common_price
#print axioms FinalWeave.SourceView.erase_common
#print axioms FinalWeave.SourceView.cut_price
#print axioms FinalWeave.SourceView.side_cost
#print axioms FinalWeave.SourceView.cannot_factor
