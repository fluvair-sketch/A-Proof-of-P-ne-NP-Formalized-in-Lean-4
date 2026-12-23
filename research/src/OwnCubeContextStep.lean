import OwnCubeClockLoss
import OwnCubeTwoOld
import OwnCubeMarkedWord

/-! The mixer sees the complete local query, including clock,
control, heads, addresses and values. It may implement an arbitrary
Boolean rule at each word. The hypothesis is that on the fixed page
it preserves a passing row of every family of legal, short circuits.
For the step below only explicitly constructed small circuits occur. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Quant
open Pinned (GoodAt)
open NativeJoin (prior Old heads letters)
open scoped Classical
noncomputable section

abbrev Rule (ι : Type) := Bits → (ι → Bool) → Bool
def sectionAt (P : Packet) {ι : Type} (f : Rule ι) (x : ι → Bool) :
    BoolInv 2 P.D.toTM.Q := fun t m a v => f (query P.D P.w t m a v) x
def mix (P : Packet) {ι : Type} (f : Rule ι) (C : ι → RawCircuit) :
    BoolInv 2 P.D.toTM.Q :=
  fun t m a v => f (query P.D P.w t m a v) (fun i => inv P (C i) t m a v)

def Paid (P : Packet) (n : ℕ) {ι : Type} (C : ι → RawCircuit) :=
  ∀ i, (C i).WellFormed (width P.w) ∧ (C i).encode.length≤n^3

def Reliable (P : Packet) (n : ℕ) {ι : Type} (f : Rule ι) :=
  ∀ C : ι → RawCircuit, Paid P n C →
    ∀ r, (∀ i, GoodAt P (inv P (C i)) r) → GoodAt P (mix P f C) r

variable {ι : Type} {f : Rule ι} {P : Packet} {n t : ℕ} {r : Bits}
    {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {x y : ι → Bool} {C : ι → RawCircuit}

def key (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (v : Old) :=
  query P.D P.w t m (heads m) (letters (v (.inr false)) (v (.inr true)))

def Assign (P : Packet) (t : ℕ) (s : Bits) (C : ι → RawCircuit) (x y z : ι → Bool) :=
  ∀ i, (∀ m a v, inv P (C i) t m a v = if query P.D P.w t m a v=s then y i else x i) ∧
    ∀ m a v, inv P (C i) (t+1) m a v=z i

theorem paint (clock : P.w=2*n+3) (large : 4096≤n) (early : t+1<2^P.w)
    (m : Meta P.D.toTM.Q) (v : Old) (x y z : ι → Bool) :
    ∃ C, Paid P n C ∧ Assign P t (key P t m v) C x y z := by
  have len : (key P t m v).length=width P.w := fixed _ _ _
  choose C h using fun i => MarkedWord.paint P clock large early len (x i) (y i) (z i)
  exact ⟨C,fun i => ⟨(h i).1,(h i).2.1⟩,fun i => (h i).2.2⟩

variable {z : ι → Bool}

theorem individual (assign : Assign P t (key P t m v) C x y z)
    (inj : Function.Injective a) (i : ι) (old : prior (inv P (C i)) t m a v=true) :
    x i=true ∧ y i=true := by
  obtain ⟨g,_,_,other,diff⟩ := TwoOld.another (P:=P) old inj
  have atHead := NativeJoin.heads_available old
  rw [(assign i).1,key,ite_eq_right diff] at other
  rw [(assign i).1,key,ite_eq_left rfl] at atHead
  exact ⟨other,atHead⟩

theorem joint (assign : Assign P t (key P t m v) C x y z)
    (general : prior (sectionAt P f x) t m a v=true)
    (special : f (key P t m v) y=true) : prior (mix P f C) t m a v=true := by
  apply (testAllKeep_iff _).mpr
  intro g j
  have ref := (testAllKeep_iff _).mp general g j
  dsimp only at ref ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at ref
    let q := fun l => extendAddr m a (keepSelector g j l)
    let w := fun l => v (keepSelector g j l)
    change f (query P.D P.w t m q w) (fun i => inv P (C i) t m q w)=true
    by_cases eq : query P.D P.w t m q w=key P t m v
    · have same : (fun i => inv P (C i) t m q w)=y := funext fun i =>
        ((assign i).1 _ _ _).trans (ite_eq_left eq)
      rw [same,eq];exact special
    have same : (fun i => inv P (C i) t m q w)=x := funext fun i =>
      ((assign i).1 _ _ _).trans (ite_eq_right eq)
    rw [same];exact ref
  rfl

theorem transmit (clock : P.w=2*n+3) (large : 4096≤n) (limit : P.d<2^P.w)
    (law : Reliable P n f)
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (active : Staged.active P t m a v)
    (general : prior (sectionAt P f x) t m a v=true)
    (special : f (key P t m v) y=true)
    (same : ∀ i, x i=true ∧ y i=true → z i=true) :
    sectionAt P f z (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true := by
  obtain ⟨C,paid,test⟩ := paint clock large (lt_of_le_of_lt active.1 limit) m v x y z
  have inputs (i) : GoodAt P (inv P (C i)) r := by
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition]
    intro _ old
    rw [(test i).2]
    exact same i (individual test ((distinctB_correct _).mp active.2.2.1) i old)
  have result := law _ paid r inputs
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition] at result
  have next := result active (joint test general special)
  rw [mix,show (fun i => inv P (C i) (t+1) (Staged.after P m v) a (Staged.contents P m a v))=z from
    funext (fun i => (test i).2 _ _ _)] at next
  exact next

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.individual
#print axioms CoastlineQ.Own.Cube.Context.transmit
