import OwnBox
import OwnRomKeys

/-! Any subset of the encoded words in one local box can be
removed using a shared low-word truth table. The membership
check for the box is computed before the table result is used. -/
namespace CoastlineQ.Own.Box
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Bus (Reading Has Calc Field)
open Quant Backward
open scoped Classical
noncomputable section

variable {X : Type} {S : Bus.Inputs X} {C : RawCircuit} {v : X → ℕ}
    {w B τ H I : ℕ} {D : TMDesc}

theorem zone (f : Field S C w v) (B H : ℕ) :
    Calc S C (18*(w+1)) (fun x => Cone.near w B H (v x)) := by
  apply ((Bus.below f (B+H+1)).or (Bus.below f (2^w-H)).neg).adjust (by omega)
  intro x
  have := f.fit x
  unfold Cone.near
  omega

theorem limit (f : Field S C w v) (I : ℕ) :
    Calc S C (8*(w+1)) (fun x => v x=I) := by
  apply (Bus.low_eq f le_rfl I).adjust le_rfl
  intro x
  rw [Nat.mod_eq_of_lt (f.fit x)]

theorem window (I B τ H : ℕ) :
    Calc (Bus.panel D w) [] (139*(w+1)) (inside I B τ H) := by
  have empty := Bus.initial (Bus.panel D w)
  have t := Bus.time (D:=D) (w:=w) empty
  have inp := limit (Bus.inp (D:=D) (w:=w) empty) I
  have wh := zone (Bus.work (D:=D) (w:=w) empty) B H
  have oh := zone (Bus.out (D:=D) (w:=w) empty) B H
  have addr (i : Fin 2) := zone (Bus.number (D:=D) (w:=w) i empty) B H
  have bound := ((Bus.below t (τ-H)).neg.and (Bus.below t (τ+1)))
  apply (bound.and (inp.and (wh.and (oh.and ((addr 0).and (addr 1)))))).adjust (by omega)
  intro x
  simp only [inside,Bus.first,Bus.inNo,Bus.workNo,Bus.outNo,Bus.addrNo,
    not_lt,Nat.lt_succ_iff,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    refine ⟨a,b,c,d,e,?_⟩
    intro i;fin_cases i
    · exact f
    exact g
  rintro ⟨a,b,c,d,e,f⟩
  exact ⟨a,b,c,d,e,f 0,f 1⟩

def cost (D : TMDesc) (w B H : ℕ) :=
  140*(w+1)+128*2^(Keys.arity D (low w B H))/(Keys.arity D (low w B H)+1)+3

theorem permit (fit : D.w<w) (F : Reading D w → Prop) (I B τ H : ℕ) :
    Calc (Bus.panel D w) [] (cost D w B H-2)
      (fun x => inside I B τ H x → F x) := by
  let b := low w B H
  let f := fun u : Bits => ∃ y : Reading D w,
    inside I B τ H y ∧ Keys.key D w b y=u ∧ F y
  have v := Keys.compile fit (show b≤w from min_le_left ..) f
  apply ((window I B τ H).imp v).adjust
  · unfold cost b;omega
  intro x
  refine ⟨fun g hx => ?_,fun g hx => ⟨x,hx,rfl,g hx⟩⟩
  obtain ⟨y,hy,eq,u⟩ := g hx
  exact (recover hy hx eq) ▸ u

def label (x : Reading D w) := query D w x.t x.m x.a x.v

theorem identifies (x y : Reading D w) (fit : D.w<w) (eq : label x=label y) : x=y := by
  obtain ⟨t,m,a,v⟩ := injective fit x.bound y.bound eq
  cases x;cases y
  rw [Reading.mk.injEq]
  exact ⟨t,m,a,v⟩

variable {j : ℕ} (A : TM j) (x : Qualified A)

theorem contains (τ H : ℕ) (z : Reading (packet A x).D (packet A x).w)
    (m : label z∈Cone.pool A x τ H) :
    inside (Park.origin A) (Cone.base j) τ H z := by
  obtain ⟨t,q,a,v,eq,f,h⟩ := Cone.fields A x τ H m
  let y : Reading (packet A x).D (packet A x).w := ⟨t,q,a,v,f⟩
  have e : z=y := identifies z y (Own.legal A x).1.fit eq
  rw [e]
  exact h

theorem guard (τ H : ℕ) (Y : Set Bits) :
    Calc (Bus.panel (packet A x).D (packet A x).w) []
      (cost (packet A x).D (packet A x).w (Cone.base j) H-2)
      (fun y => label y ∈ Cone.pool A x τ H → label y∈Y) := by
  have g := permit (Own.legal A x).1.fit
    (fun y => label y ∈ Cone.pool A x τ H → label y∈Y)
    (Park.origin A) (Cone.base j) τ H
  apply g.adjust le_rfl
  exact fun y => ⟨fun k m => k (contains A x τ H _ m) m,fun k _ => k⟩

end
end CoastlineQ.Own.Box
#print axioms CoastlineQ.Own.Box.window
#print axioms CoastlineQ.Own.Box.permit
#print axioms CoastlineQ.Own.Box.guard
