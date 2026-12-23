import QuantSite
import QuantClock
import QuantApplication

/-! Endpoints. A successful inductive response to one prescribed
time/head obligation is enough per *type*, uniformly over the positions
of that type. If no global certificate exists on arbitrarily large
negative instances, one specific type and one side cannot be paid.
This file assumes neither P=NP nor P≠NP. -/
namespace CoastlineQ.Quant.Final
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits width)
open scoped Classical
noncomputable section

variable {P : Packet} {D : TMDesc} {X : Type} {F : Scale.Family D X}
variable {dom body : Language} {field : Bits → ℕ} {q : Polynomial ℕ} {f : Bits → Bits}

def oneTask (P : Packet) (n : ℕ) (k : QuantOrigin.Key P.D.toTM) (s : Bool) :=
  ∃ C : RawCircuit, C.WellFormed (width P.w) ∧
    Stop.inductiveOn P id (Raw.labels (width P.w) C) ∧
    Side.multiplier P.D*C.encode.length≤n^3 ∧ Site.avoid P k s C

def split (F : Scale.Family D X) :=
  ∀ k∈Stop.exits D.toTM, ∀ s : Bool, ∃ n, ∀ x, n≤Scale.n F x →
    oneTask (Scale.atPacket F x) (Scale.n F x) k s

theorem invoice (D : TMDesc) : Side.multiplier D=528*((Stop.exits D.toTM).card+13)^2 := by
  unfold Side.multiplier Side.factor Raw.factor
  ring

theorem combine {n : ℕ} (codec : Stop.Codec P) (start : Stop.safeStart P)
    (w : P.w=2*n+3) (n0 : Side.threshold P.D≤n)
    (pay : ∀ k∈Stop.exits P.D.toTM, ∀ s, oneTask P n k s) :
    Binary.works P n := by
  apply Side.enough codec start w n0
  intro k m s
  obtain ⟨C,ok,h,cap,exclude⟩ := pay k m s
  exact ⟨C,(Site.iff_local codec ok h).mpr exclude,cap⟩

/-- The threshold for each local predicate can be chosen separately.
The actual packets themselves may be indexed by any type X. -/
theorem common (ok : Pressure.legal F) (pay : split F) :
    ∃ n, ∀ x, n≤Scale.n F x → Binary.works (Scale.atPacket F x) (Scale.n F x) := by
  by_contra! obstruction
  obtain ⟨i,e,s,again⟩ := General.main ok obstruction
  obtain ⟨n,enough⟩ := pay i e s
  obtain ⟨x,l,_,_,hard,_⟩ := again 0 n
  obtain ⟨C,w,h,c,exclude⟩ := enough x l
  exact not_lt.mpr c (hard.2 C ((Site.iff_local (ok x).1 w h).mpr exclude))

theorem produce (ok : Pressure.legal F) (link : Scale.links F dom body field) (pay : split F) :
    ∃ m, ∀ x, m≤Scale.n F x →
      ∃ W : RawCircuit, W.WellFormed (width (Scale.atPacket F x).w) ∧
        W.encode.length≤(F.packet x).length^3 ∧
        (∀ r : Bits, r.length=field (F.packet x) → pair (pair (F.packet x) W.encode) r∈body) ∧
        Original dom field body (F.packet x) := by
  obtain ⟨m,all⟩ := common ok pay
  refine ⟨m,fun x large => ?_⟩
  obtain ⟨C,w,allRows⟩ := all x large
  have h (r : Bits) (l : r.length=field (F.packet x)) :=
    ((link x).row _ w.2 r l).mpr (allRows _ (l.trans (link x).size))
  exact ⟨C,w.1,w.2,h,(link x).legal,C.encode,w.2,h⟩

theorem pinned (rules : Cross.Rows dom body field q) (red : CorrectReduction bodyᶜ q f)
    (ok : Pressure.legal F) (link : Scale.links F dom body field)
    (many : General.sweepFailure F f) :
    ∃ k∈Stop.exits D.toTM, ∃ s : Bool, General.recurring F k s ∧
      (∀ n, ∃ x, n≤Scale.n F x ∧ ¬oneTask (Scale.atPacket F x) (Scale.n F x) k s) ∧
      (s=true → Side.overwrite D.toTM k ∧
        ∀ L, Origin.reliable D.toTM L → k∉QuantOrigin.keys D.toTM L) := by
  obtain ⟨k,e,s,freq⟩ := General.from_crossing rules red ok link many
  refine ⟨k,e,s,freq,?_,?_⟩
  · intro n
    obtain ⟨x,l,_,_,hard,_⟩ := freq 0 n
    refine ⟨x,l,?_⟩
    rintro ⟨C,w,h,c,exclude⟩
    exact not_lt.mpr c (hard.2 C ((Site.iff_local (ok x).1 w h).mpr exclude))
  · rintro rfl
    have all : Origin.reliable D.toTM Set.univ := fun x no => (no (Set.mem_univ _)).elim
    exact ⟨(General.author freq all).1,fun _ sound => (General.author freq sound).2⟩

theorem contradiction (rules : Cross.Rows dom body field q) (red : CorrectReduction bodyᶜ q f)
    (ok : Pressure.legal F) (link : Scale.links F dom body field)
    (many : General.sweepFailure F f) (pay : split F) : False := by
  obtain ⟨k,e,s,_,defeat,_⟩ := pinned rules red ok link many
  obtain ⟨n,h⟩ := pay k e s
  obtain ⟨x,l,bad⟩ := defeat n
  exact bad (h x l)

open KnotRoundTrip.Next.Coast.Native
theorem literal_codec (D : TMDesc) : Stop.Codec (actualPacket D) := by
  refine ⟨state_fits D,?_⟩
  change ∀ v : D.toTM.Q, nativeTrialDecodeState D v.val=some v
  intro v
  rw [nativeTrialDecodeState,dite_eq_left v.isLt]
  exact congrArg some (Fin.ext rfl)

theorem literal_negative {T : ℕ} {f : Cfg 1 D.toTM.Q}
    (path : D.toTM.reachesIn T (checkpoint D) f) (halt : D.toTM.halted f)
    (no : f.output.cells 1≠Γ.one) :
    Negative D (wires D) (deadline D) (checkpoint D) :=
  ⟨state_fits D,⟨N D+1,heads_fit D,time_fits D⟩,T,f,path,halt,no⟩

/-- No separate family or worker link is necessary for the literal
checkpoint calculation. These are the actual original trial bits. -/
theorem literal {T : ℕ} {f : Cfg 1 D.toTM.Q}
    (path : D.toTM.reachesIn T (checkpoint D) f) (halt : D.toTM.halted f)
    (no : f.output.cells 1≠Γ.one) (size : Side.threshold D≤N D)
    (pay : ∀ k∈Stop.exits D.toTM, ∀ s, oneTask (actualPacket D) (N D) k s) :
    Certified D :=
  (Binary.actual D).mpr (combine (literal_codec D)
    (Raw.start_safe (P:=actualPacket D) (literal_negative path halt no)) rfl size pay)

theorem actual_time {T : ℕ} {f : Cfg 1 D.toTM.Q}
    (path : D.toTM.reachesIn T (checkpoint D) f) (halt : D.toTM.halted f)
    (no : f.output.cells 1≠Γ.one) (inTime : T≤deadline D)
    (big : 4≤N D) (fail : ¬Certified D) :
    N D<5120000*(T+1)^2 :=
  Early.long_run (P:=actualPacket D) (literal_negative path halt no)
    path halt inTime rfl big (mt (Binary.actual D).mpr fail)

end
end CoastlineQ.Quant.Final
#print axioms CoastlineQ.Quant.Final.produce
#print axioms CoastlineQ.Quant.Final.pinned
#print axioms CoastlineQ.Quant.Final.contradiction
#print axioms CoastlineQ.Quant.Final.literal
#print axioms CoastlineQ.Quant.Final.actual_time
