import QuantEarlyBudget
import QuantScale
import QuantMenu
import QuantJoinPair

/-! General exchange. Choose a single terminal transition type,
one fixed mode of output and the old four letters before all time
thresholds and all competing inductive circuits. Only the packet,
time and actual head coordinates may still vary as indicated. -/
namespace CoastlineQ.Quant.General
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (width Bits)
open scoped Classical
noncomputable section

variable {P : Packet} {D : TMDesc} {X : Type} {F : Scale.Family D X}
  {k : QuantOrigin.Key P.D.toTM} {s : Bool} {n : ℕ}

def Cheap (P : Packet) (n : ℕ) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ Stop.inductiveOn P id (Raw.labels (width P.w) C) ∧
  2*Delay.factor P.D*C.encode.length≤n^3

def obstruction (P : Packet) (n : ℕ) (k : QuantOrigin.Key P.D.toTM) (s : Bool) :=
  (∃ C, Cheap P n C) ∧
  ∀ C, Cheap P n C →
    ∃ z y j m, Delay.horizon P.D n≤j ∧
      Canonical.frame P k s C z j m ∧ Canonical.acceptsOld P k s j m C ∧
      Canonical.incompatible P k s j m z y ∧
      ¬(Canonical.tests P C z ∧ Canonical.tests P C y)

theorem fixed_obstruction (codec : Stop.Codec P) (neg : KnotRoundTrip.Next.Coast.Native.Negative
    P.D P.w P.d P.cfg) (clock : P.w=2*n+3)
    (large : max 4 (Delay.cost P.D)≤n) (high : Side.expensive P n k s) :
    obstruction P n k s := by
  obtain ⟨g,l⟩ := max_le_iff.mp large
  constructor
  · obtain ⟨C,w,t,a⟩ := Side.one P
    refine ⟨C,w,a,?_⟩
    have cube : n≤n^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1≤3)
    rw [t]
    unfold Delay.cost at l
    omega
  · exact fun _ u => Early.late_failure codec neg clock g (Delay.room _ _ l) high u.1 u.2.1 u.2.2

def recurring (F : Scale.Family D X) (key : QuantOrigin.Key D.toTM) (mode : Bool) :=
  ∀ time lower : ℕ, ∃ x, lower≤Scale.n F x ∧ time≤Delay.horizon D (Scale.n F x) ∧
    ¬Binary.works (Scale.atPacket F x) (Scale.n F x) ∧
    Side.expensive (Scale.atPacket F x) (Scale.n F x) key mode ∧
    obstruction (Scale.atPacket F x) (Scale.n F x) key mode

/-- This is a conditional lower bound. The infinite family of
negative runs with no short certificate is not inferred from
finite tests. Only the machine, its state space and the protocol
are fixed across the family. -/
theorem main (ok : Pressure.legal F) (many : Side.manyNo F) :
    ∃ key∈Stop.exits D.toTM, ∃ mode : Bool, recurring F key mode := by
  obtain ⟨key,inE,mode,sub⟩ := Side.fixed ok many
  refine ⟨key,inE,mode,fun t n => ?_⟩
  obtain ⟨x,l,no,hard⟩ := sub (max (max n (Delay.cost D*(t+1)^2)) (max 4 (Delay.cost D)))
  obtain ⟨u,g⟩ := max_le_iff.mp l
  obtain ⟨a,b⟩ := max_le_iff.mp u
  exact ⟨x,a,Delay.large _ _ _ b,no,hard,
    fixed_obstruction (ok x).1 (ok x).2 rfl g hard⟩

set_option maxHeartbeats 720000 in
theorem author {L : Language} {i : QuantOrigin.Key D.toTM} (h : recurring F i true)
    (rel : Origin.reliable D.toTM L) :
    Side.overwrite D.toTM i ∧ i∉QuantOrigin.keys D.toTM L := by
  obtain ⟨x,l,_,_,high,_⟩ := h 0 (max 1 (Side.multiplier D*7))
  obtain ⟨n,room⟩ := max_le_iff.mp l
  have cube : Scale.n F x≤(Scale.n F x)^3 := by
    simpa using Nat.pow_le_pow_right (show 0<Scale.n F x from n) (by decide : 1≤3)
  exact Side.no_source (P:=Scale.atPacket F x) (n:=Scale.n F x) (k:=i) (L:=L) rel high (room.trans cube)

variable {dom body : Language} {field : Bits → ℕ} {q : Polynomial ℕ} {f : Bits → Bits}

def sweepFailure (F : Scale.Family D X) (f : Bits → Bits) :=
  Scale.frequent (Scale.n F) fun x => ∃ (j : ℕ) (M : TM j), Cross.allCleared M f (F.packet x)

/-- The actual physical version permits different crossing machines
at different sizes. Only one run per candidate is required. -/
theorem from_crossing (rules : Cross.Rows dom body field q) (red : CorrectReduction bodyᶜ q f)
    (ok : Pressure.legal F) (link : Scale.links F dom body field) (crossing : sweepFailure F f) :
    ∃ i∈Stop.exits D.toTM, ∃ side : Bool, recurring F i side := by
  apply main ok
  intro n
  obtain ⟨x,l,j,M,b⟩ := crossing n
  have reached : Cross.arrives M f (F.packet x) := by
    intro c size
    obtain ⟨t,u,_⟩ := b c size
    exact ⟨t,u.1⟩
  exact ⟨x,l,fun p => (Cross.both red reached).2.mpr b
    ((Cross.original rules _).mp (Pressure.packet link p))⟩

/-- To return a real guard it now suffices to pay each fixed exit
and side separately at a subcubic rate. The local circuits need not
be common to different keys, sides or packets. -/
def small (F : Scale.Family D X) (i : QuantOrigin.Key D.toTM) (s : Bool) :=
  ∀ a : ℕ, ∃ m, ∀ x, m≤Scale.n F x → ∃ C : RawCircuit,
    Side.localOK (Scale.atPacket F x) i s C ∧ a*C.encode.length≤(Scale.n F x)^3

theorem assemble (ok : Pressure.legal F)
    (pay : ∀ i∈Stop.exits D.toTM, ∀ s, small F i s) :
    ∃ m, ∀ x, m≤Scale.n F x → Binary.works (Scale.atPacket F x) (Scale.n F x) := by
  by_contra! h
  obtain ⟨i,v,s,b⟩ := main ok h
  obtain ⟨m,g⟩ := pay i v s (Side.multiplier D)
  obtain ⟨x,l,_,_,high,_⟩ := b 0 m
  obtain ⟨C,t,n⟩ := g x l
  exact (not_lt.mpr n) (high.2 C t)

theorem packet (ok : Pressure.legal F) (link : Scale.links F dom body field)
    (pay : ∀ i∈Stop.exits D.toTM, ∀ s, small F i s) :
    ∃ m, ∀ x, m≤Scale.n F x → Original dom field body (F.packet x) := by
  obtain ⟨m,v⟩ := assemble ok pay
  exact ⟨m,fun _ u => Pressure.packet link (v _ u)⟩

theorem contradiction (rules : Cross.Rows dom body field q) (red : CorrectReduction bodyᶜ q f)
    (ok : Pressure.legal F) (link : Scale.links F dom body field) (crossing : sweepFailure F f)
    (pay : ∀ i∈Stop.exits D.toTM, ∀ s, small F i s) : False := by
  obtain ⟨i,v,s,b⟩ := from_crossing rules red ok link crossing
  obtain ⟨m,g⟩ := pay i v s (Side.multiplier D)
  obtain ⟨x,l,_,_,high,_⟩ := b 0 m
  obtain ⟨C,t,n⟩ := g x l
  exact (not_lt.mpr n) (high.2 C t)

end
end CoastlineQ.Quant.General
#print axioms CoastlineQ.Quant.General.main
#print axioms CoastlineQ.Quant.General.from_crossing
#print axioms CoastlineQ.Quant.General.author
#print axioms CoastlineQ.Quant.General.packet
#print axioms CoastlineQ.Quant.General.contradiction
