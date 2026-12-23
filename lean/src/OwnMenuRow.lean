import OwnMenuWord
import OwnLineageRow
import QuantHeader

/-! Spell an actual KEEP whose ordered targets are the two physical
heads. The mandatory old reads remain in WORK, OUT order. Every
distinct selected pair is then one of the two ordered head queries,
and both of these queries are required. -/
namespace CoastlineQ.Own.Menu.Row
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native hiding two
open Quant
open NativeJoin (Old prior)
open Tickets (two Slot)
open scoped Classical
noncomputable section

variable {Q : Type}

def heads (m : Meta Q) (dir : Bool) : Addr :=
  if dir then two (.out m.outHead) (.work m.workHead)
  else two (.work m.workHead) (.out m.outHead)

def values (x y : Γ) (dir : Bool) : Ink :=
  if dir then two y x else two x y

def old (x y : Γ) (dir : Bool) : Old
  | .inl i => values x y dir i
  | .inr false => x
  | .inr true => y

theorem label {j : ℕ} (A : TM j) (q : (machine A).toTM.Q) (dir : Bool) :
    heads (metaAt A q) dir = addr j dir := rfl

theorem glyph (p : Bits) (dir : Bool) :
    values Γ.zero (Γ.ofBool (p[0]?.getD false)) dir = ink p dir := rfl

theorem different (m : Meta Q) (dir : Bool) : Function.Injective (heads m dir) := by
  intro i j eq
  cases dir <;> fin_cases i <;> fin_cases j <;> first | rfl | cases eq

theorem fits {w t : ℕ} {m : Meta Q} {a : Addr} (fit : NativeFits w t m a) (dir : Bool) :
    NativeFits w t m (heads m dir) := by
  obtain ⟨stamp,inp,wk,out,_⟩ := fit
  refine ⟨stamp,inp,wk,out,fun i => ?_⟩
  cases dir <;> fin_cases i <;> first
    | exact Nat.le_sub_one_of_lt wk
    | exact Nat.le_sub_one_of_lt out

private theorem classify (m : Meta Q) (x y : Γ) (dir : Bool) (i : Slot) :
    (extendAddr m (heads m dir) i = .work m.workHead ∧ old x y dir i = x) ∨
    (extendAddr m (heads m dir) i = .out m.outHead ∧ old x y dir i = y) := by
  cases i with
  | inl i =>
    cases dir <;> fin_cases i <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  | inr b =>
    cases b
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨rfl,rfl⟩

theorem consistent (m : Meta Q) (x y : Γ) (dir : Bool) :
    Consistent (extendAddr m (heads m dir)) (old x y dir) := by
  intro i j eq
  rcases classify m x y dir i with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases classify m x y dir j with ⟨c,d⟩|⟨c,d⟩ <;>
    rw [a,c] at eq <;> first | contradiction | exact b.trans d.symm

theorem ordered_pairs (H : BoolInv 2 Q) (t : ℕ) (m : Meta Q) (x y : Γ) (dir : Bool) :
    prior H t m (heads m dir) (old x y dir) = true ↔
      ∀ d, H t m (heads m d) (values x y d) = true := by
  constructor
  · intro support d
    cases d
    · exact Tickets.take support (.inr false) (.inr true) (by decide) (by simp [extendAddr])
    cases dir
    · exact Tickets.take support (.inl 1) (.inr false) (by decide)
        (by simp [extendAddr,heads,two])
    exact Tickets.take support (.inl 0) (.inr false) (by decide)
      (by simp [extendAddr,heads,two])
  intro both
  apply Tickets.build
  intro i j _ diff
  rcases classify m x y dir i with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases classify m x y dir j with ⟨c,d⟩|⟨c,d⟩ <;>
    rw [a,c] at diff <;> first
      | exact False.elim (diff rfl)
      | rw [a,b,c,d]; first | exact both false | exact both true

variable (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (x y : Γ) (dir : Bool)

/-- This witness is chosen without either a support set or a depth. -/
theorem make (codec : Stop.Codec P) (fit : NativeFits P.w t m (heads m dir))
    (time : t < P.d) (live : m.state ≠ P.D.toTM.qhalt)
    (next : (Staged.after P m (old x y dir)).state ≠ P.D.toTM.qhalt) :
    ∃ e : Lineage.Row P, e.ctrl = m ∧ e.old = old x y dir ∧
      ∀ (S : Set Bits) (h : ℕ),
        (∀ d, query P.D P.w t m (heads m d) (values x y d) ∈ Backward.layer P S h) →
          Lineage.Kept P S t h (heads m dir) e := by
  obtain ⟨r,len,dec⟩ := Stop.spell codec (old x y dir) fit
  have positive : r ∈ Stop.positive P := by
    refine ⟨len,?_⟩
    rw [Stop.interior,dec]
    exact next
  have active : Staged.active P t m (heads m dir) (old x y dir) :=
    ⟨time,live,(distinctB_correct _).mpr (different m dir),
      (consistentB_correct _ _).mpr (consistent m x y dir)⟩
  refine ⟨⟨r,m,old x y dir⟩,rfl,rfl,fun S h both => ⟨positive,dec,active,?_⟩⟩
  exact (ordered_pairs (Backward.view P (Backward.layer P S h)) t m x y dir).mpr
    (fun d => (Backward.see _ _ _ _ _ _).mpr (both d))

theorem select (codec : Stop.Codec P) (fit : NativeFits P.w t m (heads m dir))
    (time : t < P.d) (live : m.state ≠ P.D.toTM.qhalt)
    (next : (Staged.after P m (old x y dir)).state ≠ P.D.toTM.qhalt)
    (S : Set Bits) (both : ∀ d, query P.D P.w t m (heads m d) (values x y d) ∈ S) :
    ∃ e : Lineage.Row P, Lineage.Kept P S t 0 (heads m dir) e ∧
      e.ctrl = m ∧ e.old = old x y dir := by
  obtain ⟨e,c,a,valid⟩ := make P t m x y dir codec fit time live next
  exact ⟨e,valid S 0 both,c,a⟩

end
end CoastlineQ.Own.Menu.Row
#print axioms CoastlineQ.Own.Menu.Row.ordered_pairs
#print axioms CoastlineQ.Own.Menu.Row.make
#print axioms CoastlineQ.Own.Menu.Row.select
