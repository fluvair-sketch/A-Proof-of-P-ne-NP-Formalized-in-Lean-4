import TrueFlag
import CheckedCursor

/-! # Two reads around an actual publication

The read is made on the full current archive. Publication is append-only,
not a deletion. The inverse of a logged operation is a reconstruction of
the prior record, NOT a power to erase an already known successful answer.
-/
namespace ReadCommit
open TrueFlag CheckedCursor TwinSheet TwoCopies Geometry
open scoped Classical
noncomputable section
variable {W : Type}

abbrev State (W : Type) := List W × Pairing

def sample (R : W → Prop) (x : State W) : State W :=
  (x.1,drive x.2 (hit R x.1))

def publish (K : List W) (x : State W) : State W := (x.1++K,x.2)

def paired (R : W → Prop) (K L : List W) (x : State W) :=
  publish L (publish K (sample R (sample R x)))

def crossed (R : W → Prop) (K L : List W) (x : State W) :=
  publish L (sample R (publish K (sample R x)))

theorem undo_sample (R : W → Prop) (x : State W) : sample R (sample R x)=x := by
  simp [sample,manual]

theorem record (R : W → Prop) (K L : List W) (x : State W) :
    (paired R K L x).1 = (crossed R K L x).1 ∧ (crossed R K L x).1 = x.1++K++L := ⟨rfl,rfl⟩

theorem paired_eq (R : W → Prop) (K L : List W) (x : State W) :
    paired R K L x=(x.1++K++L,x.2) := by rw [paired,undo_sample];rfl

theorem crossed_eq (R : W → Prop) (K L : List W) (x : State W)
    (on : showAt x.2 center=true) : crossed R K L x=(x.1++K++L,drive x.2 (pulse R x.1 K)) := by
  exact Prod.ext rfl (combine on _ _)

theorem effect (R : W → Prop) (K L : List W) (x : State W) (on : showAt x.2 center=true) :
    crossed R K L x ≠ paired R K L x ↔ (∃ w ∈ K, R w) ∧ ∀ v ∈ x.1, ¬ R v := by
  rw [← meaning,crossed_eq R K L x on,paired_eq,moves on]
  cases pulse R x.1 K <;> simp [TwoCopies.free]

/-- Both displayed screens agree, even though the next checked repair
may differ. The two new packets need not be identical. -/
theorem next (R : W → Prop) (K L : List W) (x : State W) (on : showAt x.2 center=true)
    {H : Archive} (has : holds H x.2) :
    view (crossed R K L x).2 = view (paired R K L x).2 ∧
    report H (crossed R K L x).2 = (report H (paired R K L x).2 ^^ pulse R x.1 K) := by
  rw [crossed_eq _ _ _ _ on,paired_eq];exact ⟨display on _,signal has on _⟩

/-- With the two packet lengths on record, the prior full archive and
meter can be replayed. There is no live rollback in the definition. -/
def rewind (R : W → Prop) (n : ℕ) (K : List W) (z : State W) : State W :=
  let H := z.1.take n
  (H,drive (drive z.2 (hit R (H++K))) (hit R H))

theorem recover (R : W → Prop) (K L : List W) (x : State W) :
    rewind R x.1.length K (crossed R K L x)=x := by
  have back : (x.1++K++L).take x.1.length=x.1 := by rw [List.append_assoc,List.take_left]
  simp only [rewind,crossed,publish,sample,back,manual]

/-- Changing only the archive by another copy of the same candidate
cannot produce a second pulse. -/
theorem exhausted (R : W → Prop) (K L : List W) (x : State W)
    (on : showAt x.2 center=true) (event : crossed R K L x ≠ paired R K L x)
    (B C : List W) :
    crossed R B C (crossed R K L x) = paired R B C (crossed R K L x) := by
  have h := (meaning _ _ _).mpr ((effect R K L x on).mp event)
  have stay : showAt (crossed R K L x).2 center=true := ready (ready on _) _
  rw [crossed_eq _ B C _ stay,paired_eq,(record R K L x).2,one_shot _ _ _ _ _ h]
  rw [moves stay];rfl
end
end ReadCommit
