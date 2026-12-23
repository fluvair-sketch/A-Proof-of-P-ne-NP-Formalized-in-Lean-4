import OwnCubeNativeMix
import OwnCubeHornTime
import OwnCubeHornFlow
import OwnCubeRunway

/-! A mixer can change at every clock value. The two old
observations still use the same time. One legally encoded KEEP
per time forces the two-premise propagation law. Retiming does
not assert recurrence of the checkpoint on a physical run. -/
namespace CoastlineQ.Own.Cube.Mix
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Pinned (GoodAt)
open Quant
open scoped Classical
noncomputable section

variable {ι : Type} {j i n t : ℕ} {A : TM j} {P : Packet}

abbrev Clock (ι : Type) := ℕ → (ι → Bool) → Bool
def timed (P : Packet) (f : Clock ι) (C : ι → RawCircuit) : BoolInv 2 P.D.toTM.Q :=
  fun t m a v => f t (fun i => inv P (C i) t m a v)

def Local (P : Packet) (n : ℕ) (w : Bits) (f : Clock ι) :=
  ∀ C : ι → RawCircuit, (∀ i, Small P n (C i)) →
    (∀ i, GoodAt P (inv P (C i)) w) → GoodAt P (timed P f C) w

def PreservesTime (P : Packet) (n : ℕ) (f : Clock ι) :=
  ∀ t<P.d, ∃ g : HornTime.Gate P t, Local P n g.word f

theorem law {f : Clock ι} (big : 13≤(Shore.page A i).length)
    (tested : PreservesTime (Select.packet A i) (Shore.page A i).length f) :
    Flow.Rule f (Select.packet A i).d := by
  let P := Select.packet A i
  intro t h a b c rows pass
  obtain ⟨g,keep⟩ := tested _ h
  obtain ⟨C,paid,u,v,w⟩ := lift P (Shore.time_level A i) big g.sizes g.distinct a b c
  have passed (k) : GoodAt P (inv P (C k)) g.word := by
    apply (g.iff_pass _).mpr
    change Binary.observe (C k) g.key1=true ∧ Binary.observe (C k) g.key2=true →
      Binary.observe (C k) g.key3=true
    rw [u k,v k,w k]
    exact rows k
  have test := (g.iff_pass _).mp (keep C paid passed)
  change (f t (fun k => Binary.observe (C k) g.key1)=true ∧
    f t (fun k => Binary.observe (C k) g.key2)=true →
    f (t+1) (fun k => Binary.observe (C k) g.key3)=true) at test
  rw [funext u,funext v,funext w] at test
  exact test pass

theorem only_closure {s r : Bits} {C : RawCircuit} {b : ℕ}
    (miss : Chrono.Miss P (inv P C) s b) (notKeep : ¬∃ t, Slice.Decoded P t r) :
    GoodAt P (inv P C) r :=
  miss.others r (fun eq => notKeep ⟨b,eq.symm ▸ miss.label⟩)

theorem firstBit {C : ι → RawCircuit} {s : ι → Bits} {b : ι → ℕ}
    (miss : ∀ k, Chrono.Miss P (inv P (C k)) (s k) (b k))
    (codec : Stop.Codec P) (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    {f : Clock ι} (all : ∀ r, GoodAt P (timed P f C) r) :
    f 0 (fun _ => true)=true := by
  obtain ⟨B,_,_,obtainRow⟩ := Reach.capacity codec space
  let a : Addr := Tickets.two (.work 0) (.out 0)
  have small : ∀ k, addressAtMost (B+P.d) (a k) := by
    intro k;fin_cases k <;> exact Nat.zero_le _
  obtain ⟨r,_,dec⟩ := obtainRow (.initial a) small
  have distinct : distinctB a=true := by
    rw [distinctB_correct]
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | cases e
  have read (H : BoolInv 2 P.D.toTM.Q) (ok : GoodAt P H r) :
      H 0 (viewMeta P.cfg) a (Staged.initial P a)=true := by
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,testTrial,ite_eq_left distinct] at ok
    exact ok
  have eq (k) : inv P (C k) 0 (viewMeta P.cfg) a (Staged.initial P a)=true := by
    apply read
    apply only_closure (miss k)
    rintro ⟨_,_,_,_,d⟩;rw [dec] at d;cases Option.some.inj d
  have h := read _ (all r)
  rw [timed,funext eq] at h
  exact h

theorem lastBit {C : ι → RawCircuit} {s : ι → Bits} {b : ι → ℕ}
    (miss : ∀ k, Chrono.Miss P (inv P (C k)) (s k) (b k))
    (codec : Stop.Codec P) (room : P.d<2^P.w)
    {f : Clock ι} (all : ∀ r, GoodAt P (timed P f C) r) :
    f P.d (fun _ => false)=false := by
  let a : Addr := Tickets.two (.work 0) (.out 1)
  let m : Meta P.D.toTM.Q := ⟨P.D.toTM.qhalt,0,0,0⟩
  let v : Ink := fun _ => Γ.one
  have little : 1<2^P.w := Nat.one_lt_two_pow ((Nat.zero_le _).trans_lt codec.fit).ne'
  have bound : ∀ i, addressAtMost (2^P.w-1) (a i) := by
    intro i;fin_cases i
    · exact Nat.zero_le _
    exact Nat.le_sub_one_of_lt little
  obtain ⟨r,_,dec⟩ := Stop.spelling codec P.d m a v bound
  rw [Park.clip room] at dec
  have act : P.d≤P.d ∧ (Stop.project P.w m).state=P.D.toTM.qhalt ∧
      distinctB a=true ∧ dangerB a v=true :=
    ⟨le_rfl,rfl,(distinctB_correct _).mpr (by
      intro i j e;fin_cases i <;> fin_cases j <;> first | rfl | cases e),
      (dangerB_correct _ _).mpr ⟨1,rfl,rfl⟩⟩
  have read (H : BoolInv 2 P.D.toTM.Q) (ok : GoodAt P H r) :
      H P.d (Stop.project P.w m) a v=false := by
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,testTrial,ite_eq_left act,
      Bool.not_eq_true'] at ok
    exact ok
  have eq (k) : inv P (C k) P.d (Stop.project P.w m) a v=false := by
    apply read
    apply only_closure (miss k)
    rintro ⟨_,_,_,_,d⟩;rw [dec] at d;cases Option.some.inj d
  have h := read _ (all r)
  rw [timed,funext eq] at h
  exact h

end
end CoastlineQ.Own.Cube.Mix
#print axioms CoastlineQ.Own.Cube.Mix.law
#print axioms CoastlineQ.Own.Cube.Mix.firstBit
#print axioms CoastlineQ.Own.Cube.Mix.lastBit
