import OwnCubeHornRow

/-! Change the time field alone. The new word is a genuine active
KEEP; the starting metadata and symbols are held fixed, with no claim
that the computation returns to that configuration at the later tick. -/
namespace CoastlineQ.Own.Cube.HornTime
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native
open Quant
open Menu.Row (heads values old)
noncomputable section

abbrev Reader := HornRow.Reader

structure Gate (P : Packet) (t : ℕ) where
  base : HornRow.Gate P
  word : Bits
  len : word.length = trialBitLength 2 P.w
  dec : decodeTrialBits (k:=2) P.w P.state word =
    some (.closure t base.m (heads base.m true) (old base.x base.y true))
  active : Staged.active P t base.m (heads base.m true) (old base.x base.y true)
  tick : t+1 < 2^P.w

variable {P : Packet} {k t u : ℕ}

theorem retime (base : HornRow.Gate P) (codec : Stop.Codec P) (room : P.d < 2^P.w)
    (t : ℕ) (time : t < P.d) : ∃ g : Gate P t, g.base = base := by
  have fit := (Early.oldFits (P:=P) base.dec).1
  have small : NativeFits P.w t base.m (heads base.m true) :=
    ⟨time.trans room,fit.2⟩
  obtain ⟨r,len,dec⟩ := Stop.spell codec (old base.x base.y true) small
  exact ⟨⟨base,r,len,dec,⟨time,base.active.2⟩,lt_of_le_of_lt time room⟩,rfl⟩

theorem make (A : TM k) (i t : ℕ) (time : t < (Select.packet A i).d) :
    Nonempty (Gate (Select.packet A i) t) := by
  obtain ⟨base⟩ := HornRow.make A i
  obtain ⟨_,_,room⟩ := Select.space A i
  obtain ⟨g,_⟩ := retime base (Select.codec A i) ((Nat.le_add_left ..).trans_lt room) t time
  exact ⟨g⟩

def shift (t : ℕ) (H : Reader P) : Reader P := fun u => H (t+u)

namespace Gate
variable (g : Gate P t)

def eval1 (H : Reader P) := g.base.eval1 (shift (P:=P) t H)
def eval2 (H : Reader P) := g.base.eval2 (shift (P:=P) t H)
def next (H : Reader P) := g.base.next (shift (P:=P) t H)

def key1 := query P.D P.w t g.base.m (heads g.base.m false) (values g.base.x g.base.y false)
def key2 := query P.D P.w t g.base.m (heads g.base.m true) (values g.base.x g.base.y true)
def key3 := query P.D P.w (t+1) (Staged.after P g.base.m (old g.base.x g.base.y true))
  (heads g.base.m true) (Staged.contents P g.base.m (heads g.base.m true) (old g.base.x g.base.y true))

theorem sizes : g.key1.length = width P.w ∧ g.key2.length = width P.w ∧
    g.key3.length = width P.w :=
  ⟨fixed _ _ _,fixed _ _ _,fixed _ _ _⟩

theorem prior (H : Reader P) :
    NativeJoin.prior H t g.base.m (heads g.base.m true) (old g.base.x g.base.y true) = true ↔
      g.eval1 H = true ∧ g.eval2 H = true :=
  g.base.prior (shift (P:=P) t H)

theorem iff_pass (H : Reader P) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state H g.word = true ↔
      (g.eval1 H = true ∧ g.eval2 H = true → g.next H = true) := by
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ g.dec,Stop.transition,imp_iff_right g.active,g.prior H]
  rfl

theorem transport (H : Reader P) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state H g.word =
      testTrialBits P.D.toTM P.cfg P.d P.w P.state (shift (P:=P) t H) g.base.word :=
  Bool.eq_iff_iff.mpr ((g.iff_pass H).trans (g.base.iff_pass _).symm)

theorem stamps {m n : Meta P.D.toTM.Q} {a b : Addr} {v y : Ink}
    (ht : t < 2^P.w) (hu : u < 2^P.w)
    (eq : query P.D P.w t m a v = query P.D P.w u n b y) : t = u := by
  rw [Coast.Native.format,Coast.Native.format,typedInvHeader,typedInvHeader] at eq
  simp only [List.append_assoc] at eq
  exact faithful ht hu (Coast.Native.two (by rw [Nat.length_toBits,Nat.length_toBits]) eq).1

theorem distinct : g.key1 ≠ g.key2 ∧ g.key1 ≠ g.key3 ∧ g.key2 ≠ g.key3 := by
  have tick := g.tick
  refine ⟨?_,fun h => (Nat.ne_of_lt (Nat.lt_succ_self t))
    (stamps (P:=P) (Nat.lt_of_succ_lt tick) tick h),
    fun h => (Nat.ne_of_lt (Nat.lt_succ_self t)) (stamps (P:=P) (Nat.lt_of_succ_lt tick) tick h)⟩
  intro eq
  rw [key1,key2,Coast.Native.format,Coast.Native.format] at eq
  simp only [List.append_assoc] at eq
  exact Bool.false_ne_true (List.cons.inj (List.append_cancel_left eq)).1

theorem different_time (other : Gate P u) (ne : t ≠ u) : g.word ≠ other.word := by
  intro eq
  have left := g.dec
  rw [eq] at left
  exact ne (Trial.closure.inj (Option.some.inj (left.symm.trans other.dec))).1

variable {A : TM k} {i : ℕ}

theorem width_eq (g : Gate (Select.packet A i) t) :
    g.word.length = Shore.width (Shore.page A i) :=
  g.len.trans (Shore.packet_length A i).symm

theorem raw (g : Gate (Select.packet A i) t) (C : RawCircuit) :
    Shore.rawTest (Shore.page A i) C.encode g.word = [true] ↔
      (g.eval1 (inv (Select.packet A i) C) = true ∧ g.eval2 (inv (Select.packet A i) C) = true →
        g.next (inv (Select.packet A i) C) = true) := by
  rw [Shore.worker]
  refine Iff.trans ?_ (g.iff_pass _)
  exact ⟨fun h => (List.cons.inj h).1,fun h => congrArg (fun b => [b]) h⟩

theorem demand_iff (g : Gate (Select.packet A i) t) (C : RawCircuit) :
    Feedback.Native.demand (Shore.page A i) C.encode g.word ↔
      (g.eval1 (inv (Select.packet A i) C) = true ∧ g.eval2 (inv (Select.packet A i) C) = true →
        g.next (inv (Select.packet A i) C) = true) := by
  have valid : Shore.page A i ∈ Shore.dom := NativeSafety.uniformCompactDomain_own A i
  rw [Feedback.Native.demand,Shore.applies,and_iff_right valid,g.raw]

end Gate
end
end CoastlineQ.Own.Cube.HornTime
#print axioms CoastlineQ.Own.Cube.HornTime.retime
#print axioms CoastlineQ.Own.Cube.HornTime.make
#print axioms CoastlineQ.Own.Cube.HornTime.Gate.distinct
#print axioms CoastlineQ.Own.Cube.HornTime.Gate.different_time
#print axioms CoastlineQ.Own.Cube.HornTime.Gate.prior
#print axioms CoastlineQ.Own.Cube.HornTime.Gate.iff_pass
#print axioms CoastlineQ.Own.Cube.HornTime.Gate.transport
#print axioms CoastlineQ.Own.Cube.HornTime.Gate.demand_iff
