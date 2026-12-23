import OwnCubeContextFold

/-! Every cutoff is realizable by a rule which preserves all the
native rows. Use a full reference predicate, meeting it with one
ordinary column until the cutoff. Price is not assigned to the
reference by this construction. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Pinned (GoodAt)
open Quant
open NativeJoin (meet prior Old)
open scoped Classical
noncomputable section

variable {ι : Type} {P : Packet} {n t k l : ℕ} {A : TM k}
    {r : Bits} {C : RawCircuit} {R : Bits → Bool}

def stamp (P : Packet) (w : Bits) := Nat.fromBits (w.take P.w)
def switch (P : Packet) (R : Bits → Bool) (h : ℕ) (index : ι) : Rule ι :=
  fun w a => R w && (if h≤stamp P w then true else a index)

def widened (P : Packet) (C : RawCircuit) (h : ℕ) : BoolInv 2 P.D.toTM.Q :=
  fun t m a v => if h≤stamp P (query P.D P.w t m a v) then true else inv P C t m a v

def Reference (P : Packet) (R : Bits → Bool) :=
  ∀ r, GoodAt P (applyAt P.D P.w R) r

theorem stamp_at (small : t<2^P.w) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink) :
    stamp P (query P.D P.w t m a v)=t := by
  rw [stamp,Coast.Native.format,typedInvHeader]
  simp only [List.append_assoc]
  rw [List.take_left' (Nat.length_toBits P.w t),Nat.fromBits_toBits small]

private theorem same_old {J L : BoolInv 2 P.D.toTM.Q} {m : Meta P.D.toTM.Q}
    {a : Addr} {v : Old} (eq : ∀ m a v, J t m a v=L t m a v)
    (h : prior J t m a v=true) : prior L t m a v=true := by
  apply (testAllKeep_iff _).mpr
  intro k hk
  have ok := (testAllKeep_iff _).mp h k hk
  dsimp only at ok ⊢
  split
  · next g => rw [ite_eq_left g,eq] at ok;exact ok
  rfl

theorem safe (room : P.d<2^P.w) (ref : Reference P R) (h : ℕ)
    (good : GoodAt P (inv P C) r) :
    GoodAt P (NativeJoin.meet (applyAt P.D P.w R) (widened P C h)) r := by
  have previous := ref r
  unfold GoodAt testTrialBits at previous good ⊢
  cases e : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some row =>
    rw [e] at previous good
    apply NativeJoin.safe
    cases row with
    | forbid => exact Or.inl previous
    | initial a =>
      refine ⟨previous,?_⟩
      simp only [testTrial] at good ⊢
      split
      · rename_i ok
        rw [ite_eq_left ok] at good
        unfold widened
        split
        · rfl
        exact good
      rfl
    | closure t m a v =>
      refine ⟨previous,?_⟩
      rw [Stop.transition] at good ⊢
      intro act pre
      have live := act.1.trans room
      have endAt : t+1<2^P.w := lt_of_le_of_lt act.1 room
      rw [widened,stamp_at endAt]
      by_cases seen : h≤t+1
      · exact ite_eq_left seen
      rw [ite_eq_right seen]
      exact good act (same_old (P:=P) (fun m a v => by
        rw [widened,stamp_at live,ite_eq_right (by omega : ¬h≤t)]) pre)

theorem switch_ok (room : P.d<2^P.w) (ref : Reference P R) (h : ℕ) (index : ι) :
    Reliable P n (switch P R h index) := by
  intro C _ r all
  exact safe room ref h (all index)

theorem switch_bit (ref : Reference (Select.packet A l) R)
    (act : Bare.RealAt A l t r) (one : Fault (Shore.page A l) C.encode r) (h : ℕ) (index : ι) :
    Positive (Select.packet A l) (switch (Select.packet A l) R h index) r ↔ h≤t+1 := by
  let P := Select.packet A l
  have hit := Chrono.miss act one
  obtain ⟨z,y,path,step,dec⟩ := act
  have label : decodeTrialBits (k:=2) P.w P.state r =
      some (.closure t (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)) := dec
  have legal := (hit.at_time _ _ _ label).1
  have prev := Mix.old_real (G:=applyAt P.D P.w R) (Select.codec A l) (Select.space A l)
    ref path step dec legal.1
  have next := ref r
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ label,Stop.transition] at next
  have seen := next legal prev
  obtain ⟨_,_,wide⟩ := Select.space A l
  have room : t+1<2^P.w := lt_of_le_of_lt legal.1 ((Nat.le_add_left ..).trans_lt wide)
  constructor
  · rintro ⟨u,m,a,v,d,test⟩
    cases Option.some.inj (d.symm.trans label)
    rw [sectionAt,switch,stamp_at room,Bool.and_eq_true] at test
    by_contra bad
    have last := test.2
    rw [ite_eq_right bad] at last
    exact Bool.false_ne_true last
  intro le
  refine ⟨_,_,_,_,label,?_⟩
  rw [sectionAt,switch,stamp_at room,ite_eq_left le,Bool.and_true]
  exact seen

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.switch_ok
#print axioms CoastlineQ.Own.Cube.Context.switch_bit
