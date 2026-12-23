import OwnCubeCross
import OwnPortAccess

/-! Locally recognize a centered board after running any given
dialogue. The original decision tree remains in place. A leaf
returning a board row probes the corresponding original address;
all other leaves can return the center answer immediately. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.CircuitCode
open PNP.Replay
open KnotRoundTrip.Next
open Feedback.Native
open Port
open scoped Classical
noncomputable section

variable {E r h : ℕ} (b : Board E)

def Joint (U : Finset (Slot E)) (R : W → W) (p : Dialogue Bool r h) :=
  p.call b.base=defend R b.page b.base ∧
    ∀ i∈U, p.call (b.codes i).encode=defend R b.page (b.codes i).encode

def label (v : W) : Option (Slot E) :=
  Function.extend b.row some (fun _ => none) v

theorem label_row (i : Slot E) : label b (b.row i)=some i :=
  b.distinct.extend_apply _ _ i

def decideLeaf (center ans code : W) :=
  match label b ans with
  | none => center
  | some i => if code[b.site i]?=some false then ans else center

theorem leaf_center (center ans : W) : decideLeaf b center ans b.base=center := by
  unfold decideLeaf
  split
  · rfl
  next i _ =>
    rw [(b.single i).2.2.1]
    rfl

theorem leaf_code (center : W) (i : Slot E) :
    decideLeaf b center (b.row i) (b.codes i).encode=b.row i := by
  rw [decideLeaf,label_row]
  exact ite_eq_left (b.single i).2.1

/-- Extra indices in a stop node are unused budget. This makes
room for any larger allowance without adding more actual probes. -/
def extend (center : W) (extra : ℕ) :
    {r h : ℕ} → Dialogue Bool r h → Dialogue Bool (extra+r+1) h
  | _,_,.stop ans =>
    match label b ans with
    | none => .stop center
    | some i => .read (b.site i) (fun v => .stop (if v=some false then ans else center))
  | _,_,.read k next => .read k (fun v => extend center extra (next v))
  | _,_,.ask f next => .ask f (fun v => extend center extra (next v))

theorem extend_call (center : W) (extra : ℕ) (p : Dialogue Bool r h) (code : W) :
    (extend b center extra p).call code=decideLeaf b center (p.call code) code := by
  induction p with
  | stop ans =>
    simp only [extend,Dialogue.call,Dialogue.run,decideLeaf]
    split <;> rfl
  | read k next ih => exact ih (code[k]?)
  | ask f next ih => exact ih (f code)

theorem extend_legal (center : W) (extra : ℕ) (p : Dialogue Bool r h)
    (Q : W → W → Bool) (φ : W) :
    Legal Q φ (extend b center extra p) ↔ Legal Q φ p := by
  induction p with
  | stop ans =>
    rw [extend]
    split
    · exact iff_of_true trivial trivial
    exact iff_of_true (fun _ => trivial) trivial
  | read k next ih => exact forall_congr' ih
  | ask f next ih => exact and_congr_right (fun _ => forall_congr' ih)

variable {R : W → W}

theorem extend_joint (U : Finset (Slot E)) (audit : Crossing.contest R)
    (p : Dialogue Bool r h) (ok : Fits b U p) (extra : ℕ) :
    Joint b U R (extend b (defend R b.page b.base) extra p) := by
  constructor
  · rw [extend_call,leaf_center]
  intro i hi
  rw [extend_call,ok i hi,leaf_code]
  exact (b.forced audit i).symm

/-- A single extra read suffices for all survivors at once,
preserving the original formula at every context node. -/
theorem one_more (U : Finset (Slot E)) (audit : Crossing.contest R)
    (p : Dialogue Bool r h) (ok : Fits b U p) :
    ∃ q : Dialogue Bool (r+1) h, Joint b U R q ∧
      ∀ Q φ, Legal Q φ q ↔ Legal Q φ p := by
  have ready : ∃ q : Dialogue Bool (0+r+1) h, Joint b U R q ∧
      ∀ Q φ, Legal Q φ q ↔ Legal Q φ p :=
    ⟨_,extend_joint b U audit p ok 0,extend_legal b _ _ _⟩
  rwa [Nat.zero_add] at ready

theorem on_survivors (U : Finset (Slot E)) (audit : Crossing.contest R)
    (p : Dialogue Bool r h)
    (ok : ∀ i∈U, p.call (b.codes i).encode=defend R b.page (b.codes i).encode) :
    ∃ q : Dialogue Bool (r+1) h, Joint b U R q ∧
      ∀ Q φ, Legal Q φ q ↔ Legal Q φ p :=
  one_more b U audit p (fun i hi => (ok i hi).trans (b.forced audit i))

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.extend_call
#print axioms CoastlineQ.Own.Cube.extend_legal
#print axioms CoastlineQ.Own.Cube.one_more
#print axioms CoastlineQ.Own.Cube.on_survivors
