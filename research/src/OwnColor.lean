import OwnMachine

/-! The input stays parked. Some control states furthermore
force the physical output head to be at 1. The rule propagates
only a one-bit mark, using a real marker for its introduction. -/
namespace CoastlineQ.Own.Park
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

structure Color (Q : Type) where
  valid : Q → Prop
  one : Q → Prop

def Pass (old fresh : Prop) (i o : Γ) (di dout : Dir3) :=
  di=idleDir i ∧ (fresh → dout=idleDir o ∧ (o=Γ.start ∨ old))

theorem keep {p : Prop} {i o : Γ} : Pass p p i o (idleDir i) (idleDir o) :=
  ⟨rfl,fun h => ⟨rfl,Or.inr h⟩⟩
theorem free {p : Prop} {i o : Γ} {d : Dir3} : Pass p False i o (idleDir i) d :=
  ⟨rfl,False.elim⟩

variable {M B : TM 1}
def Step (M : TM 1) (f : Color M.Q) (q : M.Q) (i w o : Γ) :=
  let d := M.δ q i (fun _ => w) o
  f.valid d.1 ∧ Pass (f.one q) (f.one d.1) i o d.2.2.2.1 d.2.2.2.2.2

def legal (M : TM 1) (f : Color M.Q) :=
  ∀ q i w o, q≠M.qhalt → f.valid q → Step M f q i w o

def join {X Y : Type} (f : Color X) (g : Color Y) : Color (X ⊕ Y) where
  valid := Sum.elim f.valid g.valid
  one := Sum.elim f.one g.one

theorem ordinary (f : Color M.Q) (g : Color B.Q) (l : legal M f) (r : legal B g)
    (init : g.valid B.qstart) (edge : g.one B.qstart → f.one M.qhalt) :
    legal (seqTM M B) (join f g) := by
  intro q i w o live ok
  cases q with
  | inl a =>
    by_cases h : a=M.qhalt
    · subst a
      simp only [Step,seqTM,ite_true]
      exact ⟨init,rfl,fun z => ⟨rfl,Or.inr (edge z)⟩⟩
    simp only [Step,seqTM,ite_eq_right h]
    exact l a i w o h ok
  | inr a =>
    have h : a≠B.qhalt := fun e => live (congrArg Sum.inr e)
    simp only [Step,seqTM,ite_eq_right h]
    exact r a i w o h ok

theorem fused (f : Color M.Q) (g : Color B.Q) (l : legal M f) (r : legal B g)
    (init : g.valid B.qstart) (edge : g.one B.qstart → f.one M.qhalt)
    (active : B.qstart≠B.qhalt) : legal (fusedSeqTM M B) (join f g) := by
  intro q i w o live ok
  cases q with
  | inl a =>
    by_cases h : a=M.qhalt
    · subst a
      simp only [Step,fusedSeqTM,ite_true]
      obtain ⟨v,di,c⟩ := r B.qstart i w o active init
      exact ⟨v,di,fun z => ⟨(c z).1,(c z).2.imp_right edge⟩⟩
    simp only [Step,fusedSeqTM,ite_eq_right h]
    exact l a i w o h ok
  | inr a => exact r a i w o (fun e => live (congrArg Sum.inr e)) ok

def plain (X : Type) : Color X := ⟨fun _ => True,fun _ => False⟩

def prep : Color nativePacketPrepTM.Q :=
  ⟨fun q => q=nativePacketPrepTM.qhalt,fun _ => False⟩

def clean : Color cleanupReplayTM.Q := join (plain eraseCounterTM.Q) (plain parkShortReplayTM.Q)

theorem clean_ok : legal cleanupReplayTM clean := by
  apply ordinary (M:=eraseCounterTM) (B:=parkShortReplayTM) (plain _) (plain _) _ _ trivial False.elim
  · exact fun _ _ _ _ _ _ => ⟨trivial,free⟩
  · exact fun _ _ _ _ _ _ => ⟨trivial,free⟩

def write (j : ℕ) : Color (writePackedVerdictTM j).Q :=
  ⟨fun _ => True,fun q => q.1=0 ∨ q.1=1⟩

theorem write_ok (j : ℕ) : legal (writePackedVerdictTM j) (write j) := by
  rintro ⟨p,r,a,b⟩ i w o _ _
  by_cases start : p=0
  · subst p
    exact ⟨trivial,rfl,fun _ => ⟨rfl,Or.inr (Or.inl rfl)⟩⟩
  by_cases seek : p=1
  · subst p
    simp only [Step,writePackedVerdictTM,ite_eq_right (by decide : (1:Fin 6)≠0),ite_true]
    split <;> exact ⟨trivial,rfl,fun _ => ⟨rfl,Or.inr (Or.inr rfl)⟩⟩
  by_cases save : p=2
  · simp [Step,writePackedVerdictTM,save,write,Pass]
  by_cases ret : p=3
  · by_cases h : o=Γ.start <;> simp [Step,writePackedVerdictTM,ret,h,write,Pass]
  simp [Step,writePackedVerdictTM,start,seek,save,ret,write,Pass]

end
end CoastlineQ.Own.Park
#print axioms CoastlineQ.Own.Park.ordinary
#print axioms CoastlineQ.Own.Park.fused
#print axioms CoastlineQ.Own.Park.clean_ok
#print axioms CoastlineQ.Own.Park.write_ok
