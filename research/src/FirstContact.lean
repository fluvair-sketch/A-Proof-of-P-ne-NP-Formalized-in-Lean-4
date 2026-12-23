import CausalReplay
import MemoryBit

/-! # The contact may happen strictly before the end of the search

A reversible register makes the two four-letter schedules differ at the
first accepted candidate only. There is no readout of a global OR at a
terminal control. All remaining slots still run. The reverse pass erases
the register. The public SAT query is not changed by the probe bit.
-/
namespace FirstContact
open Rectangle TwinSheet Geometry JointMove FourStroke TwoCopies MemoryBit
open Latch Book LivePairs LiveFork PNP

abbrev State := Option ℕ × Pairing

def order (h : ℕ → Bool) (i : ℕ) (r : Option ℕ) :=
  if r = none ∧ h i = true then block center else flat center

theorem four (h : ℕ → Bool) (i : ℕ) (r : Option ℕ) :
    (order h i r).length = 4 ∧ (order h i r).Perm (flat center) := by
  unfold order
  split
  · exact ⟨rfl,List.Perm.cons _ (List.Perm.swap _ _ _)⟩
  · exact ⟨rfl,List.Perm.refl _⟩

def clock (h : ℕ → Bool) : ℕ → Pairing → State
  | 0,P => (none,P)
  | n+1,P =>
    let z := clock h n P
    (gate h n z.1, walk z.2 (order h n z.1))

def finish (h : ℕ → Bool) (n : ℕ) (P : Pairing) : State :=
  let z := clock h n P
  (scan h (List.range n).reverse z.1,z.2)

theorem at_time (h : ℕ → Bool) (n : ℕ) (P : Pairing) (on : showAt P center = true) :
    clock h n P = (scan h (List.range n) none,
                   if (scan h (List.range n) none).isSome then mate P else P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clock,ih,List.range_succ,scan_snoc]
    cases e : scan h (List.range n) none with
    | none =>
      cases b : h n
      · simp [gate,order,b,flat_id]
      · simp [gate,order,b,(opposite on).1]
    | some j =>
      have lt := (Latch.witness _ _ _ e).1
      cases b : h n <;> simp [gate,order,b,flat_id,lt.ne]

theorem effect (h : ℕ → Bool) (n : ℕ) (P : Pairing) (on : showAt P center = true) :
    finish h n P = (none,if (scan h (List.range n) none).isSome then mate P else P) := by
  rw [finish,at_time h n P on];simp only [undo]

theorem visible (h : ℕ → Bool) (n : ℕ) (P : Pairing) (on : showAt P center = true) :
    (finish h n P).1 = none ∧ view (finish h n P).2 = view P ∧
    (bit (finish h n P).2 ≠ bit P ↔ ∃ i<n, h i = true) := by
  rw [effect _ _ _ on,← detects]
  cases e : (scan h (List.range n) none).isSome <;> simp [snapshot,toggle]

noncomputable section

def exitAt (q : Query) (b : Bool) (P : Pairing) :=
  (finish (Book.hit (child q b)) (Book.width q) P).2

theorem unchanged (q : Query) (b : Bool) (P : Pairing) (on : showAt P center=true) :
    view (exitAt q b P) = view P := (visible _ _ _ on).2.1

theorem recovers (q : Query) (b : Bool) (P : Pairing) (on : showAt P center=true) :
    bit (exitAt q b P) ≠ bit P ↔ yes (child q b) := by
  have w := Clockless.same_schedule (p:=q) (q:=child q b) rfl
  exact (visible _ _ _ on).2.2.trans (by rw [w];exact semantics _)

theorem obligation {q : Query} {b : Bool} (f : Forced q b) (a : Bool) (P : Pairing)
    (on : showAt P center=true) : bit (exitAt q a P) ≠ bit P ↔ a=b :=
  (recovers q a P on).trans (f.2 a)

/-- This is a decision readout on genuine public queries. The witness
pair in the definition is a fixed constant. No oracle for private states
or for the slot of first success is given to the deciding language. -/
def Predicts := ∃ L ∈ Complexity.P, ∀ q : Query,
    FixedTests.packed q ∈ L ↔ bit (exitAt q true seed) ≠ bit seed

theorem boundary : ArithmeticTransfer.SourceTransfer ↔ ¬ Predicts := by
  rw [r1_language]
  constructor
  · rintro no ⟨L,hL,ok⟩
    apply no
    exact of_policy _ hL fun q b f => ((ok q).trans (obligation f true seed hit)).trans eq_comm
  · intro h dec
    apply h
    let g := fun z : PNP.PrefixLanguage.Word => z ++ [true]
    have fp : g ∈ Complexity.FP := Complexity.Cobham.appendFn_mem_FP
      Complexity.id_mem_FP (Complexity.constFn_mem_FP [true])
    refine ⟨_,Complexity.mem_P_preimage fp dec,?_⟩
    intro q
    rw [recovers _ _ _ hit]
    change Complexity.pair q.1 q.2 ++ [true] ∈ Complexity.pairLang PrefixLanguage.Live ↔ _
    rw [show Complexity.pair q.1 q.2 ++ [true] = Complexity.pair q.1 (q.2++[true]) from
      List.append_assoc _ _ _,Complexity.mem_pairLang_pair]
    rfl
end
end FirstContact
