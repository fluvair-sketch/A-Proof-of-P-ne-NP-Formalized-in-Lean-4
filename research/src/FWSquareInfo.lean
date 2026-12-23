import FWRefundTag

/-! Exact auxiliary message length for any finite archive observation.
    Only inputs with the same observation must receive different tags.
    All decoders are existential, with no efficiency or storage guarantee. -/
namespace FinalWeave.SquareInfo
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (answer failure)
open Feedback.Native (demand)
open PNP.Weaving (Supply)
open PNP.Replay (Slot Run)
open Pairs (Input)
open _root_.Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {α : Type} {n b t u m : ℕ} {p : Bits} {F H R : Bits → Bits}
    {T : Finset Bits}

def fibre (obs : Fin n → α) (y : α) : Finset (Fin n) :=
  Finset.univ.filter fun i => obs i = y

theorem inside (obs : Fin n → α) (y : α) (i : Fin n) :
    i ∈ fibre obs y ↔ obs i = y := by simp [fibre]

def Recover (obs : Fin n → α) (b : ℕ) :=
  ∃ (tag : Fin n → Input b) (read : α → Input b → Fin n), ∀ i, read (obs i) (tag i)=i

theorem exact (hn : 0<n) (obs : Fin n → α) (b : ℕ) :
    Recover obs b ↔ ∀ y, (fibre obs y).card ≤ 2^b := by
  constructor
  · rintro ⟨tag,read,law⟩ y
    have same (i : ↥(fibre obs y)) : read y (tag i.val)=i.val := by
      have e := (inside obs y _).mp i.property
      exact (congrArg (fun a => read a (tag i.val)) e.symm).trans (law _)
    have inj : Function.Injective (fun i : ↥(fibre obs y) => tag i.val) := by
      intro i j eq
      exact Subtype.ext ((same i).symm.trans ((congrArg (read y) eq).trans (same j)))
    simpa [Input] using Fintype.card_le_of_injective _ inj
  intro cap
  have room (y : α) : Fintype.card ↥(fibre obs y) ≤ Fintype.card (Input b) := by
    simpa [Input] using cap y
  let code := fun y : α => Classical.choice (Function.Embedding.nonempty_of_card_le (room y))
  let tag := fun i : Fin n => code (obs i) ⟨i,(inside obs (obs i) i).mpr rfl⟩
  let message := fun i : Fin n => (obs i,tag i)
  have at_y (i : Fin n) (y : α) (e : obs i=y) :
      tag i=code y ⟨i,(inside obs y i).mpr e⟩ := by subst y; rfl
  have inj : Function.Injective message := by
    intro i j e
    have eq : obs i = obs j := congrArg Prod.fst e
    have bits : tag i=tag j := congrArg Prod.snd e
    rw [at_y i (obs j) eq,at_y j (obs j) rfl] at bits
    exact congrArg Subtype.val ((code _).injective bits)
  let take := Function.extend message id (fun _ => (⟨0,hn⟩ : Fin n))
  exact ⟨tag,fun y w => take (y,w),fun i => inj.extend_apply _ _ i⟩

theorem total {obs : Fin n → α} (can : Recover obs b) :
    n ≤ (Finset.univ.image obs).card * 2^b := by
  obtain ⟨tag,read,law⟩ := can
  let obs' := fun i => (⟨obs i,Finset.mem_image_of_mem obs (Finset.mem_univ i)⟩ :
    ↥(Finset.univ.image obs))
  have inj : Function.Injective (fun i => (obs' i,tag i)) := by
    intro i j eq
    have o : obs i = obs j := congrArg Subtype.val (congrArg Prod.fst eq)
    have v : tag i=tag j := congrArg Prod.snd eq
    exact (law i).symm.trans ((congrArg₂ read o v).trans (law j))
  simpa [Fintype.card_prod,Input] using Fintype.card_le_of_injective _ inj

theorem capacity {obs : Fin n → α} {L : ℕ} (can : Recover obs b)
    (cap : (Finset.univ.image obs).card ≤ L) : n ≤ L * 2^b :=
  (total can).trans (Nat.mul_le_mul_right _ cap)

def Locate (F H : Bits → Bits) (p : Bits) (T : Finset Bits) (obs : Fin n → α) (b : ℕ) :=
  ∃ (tag : Fin n → Input b) (read : α → Input b → Bits),
    ∀ i, read (obs i) (tag i) ∈ T ∧ ¬ demand p (answer F H p i.val) (read (obs i) (tag i))

theorem recover_iff (a : Trail.Final F H p n T) (hn : 0<n) (obs : Fin n → α) (b : ℕ) :
    Locate F H p T obs b ↔ Recover obs b := by
  let line : Fin n → Bits := fun i => failure F H p i.val
  constructor
  · rintro ⟨tag,read,ok⟩
    let back := Function.extend line id (fun _ => (⟨0,hn⟩ : Fin n))
    refine ⟨tag,fun y w => back (read y w),fun i => ?_⟩
    have eq : read (obs i) (tag i)=line i :=
      ((a.rows _ i.isLt).2.1.2.2 _ (ok i).1).mp (ok i).2
    change back (read (obs i) (tag i)) = i
    rw [eq]
    exact a.different.extend_apply _ _ i
  rintro ⟨tag,read,ok⟩
  refine ⟨tag,fun y w => line (read y w),fun i => ?_⟩
  dsimp only
  rw [ok i]
  exact ⟨(a.rows _ i.isLt).2.1.1,(a.diagonal i.isLt i.isLt).mpr rfl⟩

theorem locate (a : Trail.Final F H p n T) (hn : 0<n) (obs : Fin n → α) (b : ℕ) :
    Locate F H p T obs b ↔ ∀ y, (fibre obs y).card ≤ 2^b :=
  (recover_iff a hn obs b).trans (FinalWeave.SquareInfo.exact hn obs b)

def WithBank (s : Supply) (P : Pairs p m) (f : Slot (3*u) → Input m)
    (e : Corner ↪ Slot (3*u)) (F H R : Bits → Bits) (T : Finset Bits)
    (obs : Fin (t+1) → α) (b : ℕ) :=
  ∃ (tag : Fin (t+1) → Input b)
    (read : Run (3*u) → Refund.Bank (3*u) → α → Input b → Bits),
    ∀ i : Fin (t+1), let c := answer F H p i.val
                     let r := read (LastStep.account s P f e R c) (RefundTag.bank s P f R c)
                       (obs i) (tag i)
                     r∈T ∧ ¬demand p c r

theorem with_bank (a : Trail.Final F H p (t+1) T)
    (s : Supply) (P : Pairs p m) (f : Slot (3*u) → Input m)
    (e : Corner ↪ Slot (3*u)) (src : Press.SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) (pos : 0<u) (obs : Fin (t+1) → α) (b : ℕ) :
    WithBank s P f e F H R T obs b ↔ ∀ y, (fibre obs y).card ≤ 2^b := by
  rw [←locate a (Nat.succ_pos _) obs b]
  constructor
  · rintro ⟨tag,read,ok⟩
    obtain ⟨w,_,all⟩ := LastStep.all_codes a s P f e src valid inj pos
    let J := Refund.allOn (3*u)
    refine ⟨tag,read w.run (Refund.Bank.mk J (J+J-1)),fun i => ?_⟩
    have fee := (a.rows _ i.isLt).2.1.2.1
    have seen := ok i
    dsimp only at seen
    rw [←(all _ fee).2,RefundTag.fixed_bank a s P f src valid inj fee] at seen
    exact seen
  rintro ⟨tag,read,ok⟩
  exact ⟨tag,fun _ _ => read,ok⟩

end
end FinalWeave.SquareInfo
#print axioms FinalWeave.SquareInfo.exact
#print axioms FinalWeave.SquareInfo.capacity
#print axioms FinalWeave.SquareInfo.recover_iff
#print axioms FinalWeave.SquareInfo.locate
#print axioms FinalWeave.SquareInfo.with_bank
