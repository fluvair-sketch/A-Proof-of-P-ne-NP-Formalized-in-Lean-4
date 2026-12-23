import Relay

/-! # Use the calibration, uncompute both control histories, then ask again

The word U V U V is independent of the data. At the entry to the final
probe R, P and T all equal the chosen initial word. At that time their
calibration is zero; the transfer remains in S. The right-child test
is run from the plain source, NOT from a supplied SAT answer or log.
-/
namespace AfterRestore
open PNP LivePairs LiveFork TwinSheet Geometry FourStroke TwoCopies Calibrate
open FirstContact
noncomputable section

abbrev Four := Bank (Fin 4)

def load (q : Query) (b : Bool) (w : Pairing) : Four :=
  fun i => if i=3 then exitAt q b w else w

def start (q : Query) (b : Bool) (w : Pairing) : Four :=
  path center (load q b w) (RewriteGate.cross Relay.pivot)

def clean (q : Query) (b : Bool) (w : Pairing) : Four :=
  fun i => if i=3 then exitAt q b (start q b w 3) else start q b w i

theorem restore_load (q : Query) (b : Bool) (w : Pairing) (ok : showAt w center=true) :
    exitAt q b (exitAt q b w) = w := by
  have basic (v : Pairing) (t : showAt v center=true) :
      exitAt q b v = if (Latch.scan (Book.hit (child q b)) (List.range (Book.width q)) none).isSome
                      then mate v else v := by rw [exitAt,effect _ _ _ t]
  have hit : showAt (exitAt q b w) center=true := by
    rw [basic _ ok]; split
    · exact (stays w TwoCopies.cut (allowed center) center).trans ok
    · exact ok
  rw [basic _ hit,basic _ ok]; split
  · exact TwoCopies.twice _
  · rfl

theorem prepared (q : Query) (b : Bool) (w : Pairing) (ok : showAt w center=true) :
    ready center (load q b w) := by
  intro i;unfold load;split
  · have e := congrFun (congrArg Prod.fst (unchanged q b w ok)) center
    exact e.trans ok
  · exact ok

theorem restored (q : Query) (b : Bool) (w : Pairing) (ok : showAt w center=true) :
    clean q b w 0=w ∧ clean q b w 1=w ∧ clean q b w 3=w ∧
    Relay.old (pages (clean q b w))=false := by
  have m := (Relay.physical (prepared q b w ok)).2
  have h : clean q b w 0=w := m.1
  have j : clean q b w 1=w := m.2.1
  have k : start q b w 3=exitAt q b w := m.2.2.1
  refine ⟨h,j,?_,?_⟩
  · change exitAt q b (start q b w 3) = w
    rw [k,restore_load _ _ _ ok]
  · change (bit (clean q b w 0) ^^ bit (clean q b w 1)) = false
    rw [h,j,Bool.xor_self]

theorem answer (q : Query) (b : Bool) (w : Pairing) (ok : showAt w center=true) :
    Relay.nextBit (pages (clean q b w)) = true ↔ yes (child q b) := by
  have e := project (prepared q b w ok) (RewriteGate.cross Relay.pivot)
  rw [RewriteGate.implements] at e
  have k := congrFun e 2
  change bit (clean q b w 2) = (bit w ^^ !(bit w ^^ bit (exitAt q b w))) at k
  have h := (restored q b w ok).1
  rw [Relay.next,← FirstContact.recovers q b w ok]
  change (!(bit (clean q b w 0) ^^ bit (clean q b w 2))) = true ↔ _
  rw [h,k]
  exact (by decide : ∀ x y : Bool, (!(x ^^ (x ^^ !(x ^^ y)))) = true ↔ y ≠ x) _ _

def ask (q : Query) (b : Bool) (w : Pairing) :=
  Relay.addr (pages (physical center (clean q b w) Relay.probe))

theorem probe_ready (q : Query) (b : Bool) (w : Pairing) (ok : showAt w center=true) :
    ready center (clean q b w) := by
  intro i
  by_cases t : i=3
  · rw [t,(restored q b w ok).2.2.1];exact ok
  · rw [clean,ite_eq_right t,start,ReturnWords.preserve (prepared q b w ok)]
    exact prepared q b w ok i

theorem post (q : Query) (b : Bool) (w : Pairing) (ok : showAt w center=true) :
    ask q b w = Rotor.lower ↔ yes (child q b) := by
  rw [ask,step_pages (probe_ready q b w ok),← answer q b w ok]
  exact (by decide : ∀ x : Bool, (if x then Rotor.lower else center) = Rotor.lower ↔ x=true)
    (Relay.nextBit (pages (clean q b w)))

def Predict := ∃ L ∈ Complexity.P, ∀ q, FixedTests.packed q ∈ L ↔
  ask q true MemoryBit.seed = Rotor.lower

theorem boundary : ArithmeticTransfer.SourceTransfer ↔ ¬ Predict := by
  have e (q : Query) : ask q true MemoryBit.seed = Rotor.lower ↔
      bit (exitAt q true MemoryBit.seed) ≠ bit MemoryBit.seed :=
    (post q true _ MemoryBit.hit).trans (FirstContact.recovers q true _ MemoryBit.hit).symm
  rw [FirstContact.boundary]
  unfold Predict FirstContact.Predicts
  simp_rw [e]
end
end AfterRestore
