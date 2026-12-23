import ExitWriter
import QuantEarlyBudget

/-! A real failed KEEP has two counterfactual old queries in the
two address orders. Neither comes from the true run. A late
failure cannot be explained by an inherited output bit. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

open Canonical (frame payload carriedBit tests acceptsOld incompatible)
open Tickets (target two required)
variable {D : TM k} {C : RawCircuit} {i : Key P.D.toTM} {m : Meta P.D.toTM.Q}

def genuine (P : Packet) (i : Key P.D.toTM) (t : ℕ) (m : Meta P.D.toTM.Q) :=
  ActualTraceInv P.D.toTM P.cfg t m (target m.workHead) (two i.2.2.2 i.2.2.1)
def reverse (P : Packet) (i : Key P.D.toTM) (t : ℕ) (m : Meta P.D.toTM.Q) :=
  ActualTraceInv P.D.toTM P.cfg t m (two (.work m.workHead) (.out 1)) (two i.2.2.1 i.2.2.2)

theorem impossible_pair (h : Negative P.D P.w P.d P.cfg) (f : frame P i true C r t m) :
    ¬genuine P i t m ∧ ¬reverse P i t m := by
  have out := ((Canonical.test f).1 rfl).1
  let u := target m.workHead
  let v := payload i true
  obtain ⟨_,_,a,stop,_,_,_,bad⟩ := f
  have no : ¬genuine P i t m := by
    rintro ⟨q,run,d,l⟩
    have all (x : Fin 2 ⊕ Bool) : v x=viewCell q (extendAddr m u x) := by
      cases x with
      | inl j => exact l j
      | inr b =>
        cases b
        · exact l 1
        change i.2.2.2=viewCell q (.out m.outHead)
        rw [out];exact l 0
    have k := (distinctB_correct _).mp a.2.2.1
    have next := actualTraceAdvance P.D.toTM P.cfg P.d (by decide : 0<2)
      t a.1 m u v a.2.1 k ((consistentB_correct _ _).mp a.2.2.2)
      (fun g _ _ => ⟨q,run,d,fun j => all (g j)⟩)
    obtain ⟨T,z,e,w,p⟩ := h.trace
    exact actualTraceRejectsHaltOne P.D.toTM P.cfg z P.d T e w p (t+1)
      a.1 _ stop _ _ k ⟨0,rfl,bad⟩ next
  refine ⟨no,?_⟩
  rintro ⟨q,run,d,l⟩
  apply no
  refine ⟨q,run,d,fun j => ?_⟩
  fin_cases j
  · exact l 1
  exact l 0

theorem two_orders (f : frame P i true C r t m) :
    let A := invariantOfCode (k:=2) P.D P.w C
    A t m (target m.workHead) (two i.2.2.2 i.2.2.1)=true ∧
    A t m (two (.work m.workHead) (.out 1)) (two i.2.2.1 i.2.2.2)=true := by
  obtain ⟨a,b,_⟩ := Canonical.paid_old f
  rw [((Canonical.test f).1 rfl).1] at b
  exact ⟨a,b⟩

def Counterpair (P : Packet) (i : Key P.D.toTM) (C : RawCircuit) (H : ℕ) :=
  ∃ z y j m, H≤j ∧ frame P i true C z j m ∧ m.state=i.1 ∧ m.outHead=1 ∧
    acceptsOld P i true j m C ∧ ¬genuine P i j m ∧ ¬reverse P i j m ∧
    incompatible P i true j m z y ∧ ¬(tests P C z ∧ tests P C y)
def spare (P : Packet) (n : ℕ) (C : RawCircuit) :=
  C.WellFormed (Coast.Native.width P.w) ∧
  Stop.inductiveOn P id (Raw.labels (Coast.Native.width P.w) C) ∧
  2*Delay.factor P.D*C.encode.length≤n^3

theorem delay (h : Negative P.D P.w P.d P.cfg) (c : Stop.Codec P)
    (clk : P.w=2*n+3) (big : 4≤n) (high : Side.expensive P n i true)
    {H : ℕ} (room : Delay.cost P.D*(H+1)^2≤n) (p : spare P n C) :
    Counterpair P i C H := by
  obtain ⟨z,y,j,m,l,f,o,u,v⟩ := Early.late_failure c h clk big room high p.1 p.2.1 p.2.2
  have state := congrArg Prod.fst f.2.2.2.2.1
  obtain ⟨a,b⟩ := impossible_pair h f
  exact ⟨z,y,j,m,l,f,state,((Canonical.test f).1 rfl).1,o,a,b,u,v⟩

end
end KnotRoundTrip.Next.Shore.Verdict
