import QuantRows
import ThirdNeighborBridge

/-! Sharpness of the two-label threshold on the native Neighbor packet.
Projection to one specified bit merges the initial and intermediate states.
The three contradictory rows are actual 257-bit strings. The unrestricted
3644-bit circuit still passes this very packet. -/
namespace CoastlineQ.Quant.Tight
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

def P : Packet :=
  ⟨Neighbor.desc false,35,NativeJoin.Test.deadline,Neighbor.start false,Neighbor.state false⟩

/-- Zero-based position 68, the next-to-last bit of the state field. -/
def φ (x : Bits) : Bool := x[68]?.getD false
def label (m : Meta P.D.toTM.Q) : Bool := (Nat.toBits 35 m.state.val)[33]?.getD false

theorem observed (t : ℕ) (m : Meta P.D.toTM.Q) (k : Addr) (v : Ink) :
    φ (query P.D P.w t m k v) = label m := by
  change φ (query P.D 35 t m k v) = _
  rw [φ,format,typedInvHeader]
  simp only [List.append_assoc]
  rw [NativeJoin.index_right _ _ _ 33 (by rw [Nat.length_toBits]),
    List.getElem?_append_left (by rw [Nat.length_toBits];decide)]
  rfl

theorem membership (a : Finset Bool) (t : ℕ) (m : Meta P.D.toTM.Q) (k : Addr) (v : Ink) :
    reader P φ a t m k v = true ↔ label m ∈ a := by
  rw [read,observed]

/-- For a valid KEEP the two original slots are among the tested selectors.
Every other distinct selector reads the same observed state bit. -/
theorem prior_iff (a : Finset Bool) (t : ℕ) (m : Meta P.D.toTM.Q)
    (k : Addr) (v : NativeJoin.Old) (ok : distinctB k = true) :
    NativeJoin.prior (reader P φ a) t m k v = true ↔ label m ∈ a := by
  constructor
  · intro all
    have hit := NativeJoin.prior_at all Sum.inl (fun _ _ h => h) ((distinctB_correct k).mp ok)
    exact (membership a t m _ _).mp hit
  · intro yes
    rw [NativeJoin.prior,testAllKeep_iff]
    intro O mem
    dsimp only
    split
    · exact (membership a t m _ _).mpr yes
    · rfl

inductive Clause where
  | skip
  | seed
  | keep (old new : Bool)
  | ban
  deriving DecidableEq

def Clause.holds (a : Finset Bool) : Clause → Prop
  | .skip => True
  | .seed => false ∈ a
  | .keep old new => old ∈ a → new ∈ a
  | .ban => true ∉ a

def classify : Option (Trial 2 P.D.toTM.Q) → Clause
  | none => .skip
  | some (.initial k) => if distinctB k then .seed else .skip
  | some (.closure t m k v) =>
    if t < P.d ∧ m.state ≠ P.D.toTM.qhalt ∧ distinctB k ∧ consistentB (extendAddr m k) v then
      .keep (label m) (label (NativeJoin.future P.D.toTM P.cfg m v))
    else .skip
  | some (.forbid t m k v) =>
    if t ≤ P.d ∧ m.state = P.D.toTM.qhalt ∧ distinctB k ∧ dangerB k v then .ban else .skip

def kind (r : Bits) := classify (decodeTrialBits P.w P.state r)

/-- Exact classification, including malformed strings and ineligible trials. -/
theorem law (r : Bits) (a : Finset Bool) : yes P φ r a ↔ (kind r).holds a := by
  rw [same,testTrialBits,kind]
  cases decoded : decodeTrialBits (k:=2) P.w P.state r with
  | none => exact iff_of_true rfl trivial
  | some z =>
    cases z with
    | initial k =>
      simp only [testTrial,classify]
      split
      · exact membership a 0 (viewMeta P.cfg) k _
      · exact iff_of_true rfl trivial
    | closure t m k v =>
      simp only [testTrial,classify]
      split
      · rename_i active
        have old := prior_iff a t m k v active.2.2.1
        change (if NativeJoin.prior (reader P φ a) t m k v then
          reader P φ a (t+1) (NativeJoin.future P.D.toTM P.cfg m v) k
            (fun i => nextCell P.D.toTM P.cfg.input.cells m (v (.inr false)) (v (.inr true))
              (k i) (v (.inl i))) else true) = true ↔ _
        split
        · rename_i hit
          rw [membership]
          exact ⟨fun h _ => h,fun h => h (old.mp hit)⟩
        · rename_i miss
          exact iff_of_true rfl (fun h => (miss (old.mpr h)).elim)
      · exact iff_of_true rfl trivial
    | forbid t m k v =>
      simp only [testTrial,classify]
      split
      · rename_i active
        have halt : label m = true := by rw [label,active.2.1];rfl
        have see := membership a t m k v
        rw [halt] at see
        change (!(reader P φ a t m k v)) = true ↔ true ∉ a
        constructor
        · intro neg h
          rw [see.mpr h] at neg
          contradiction
        · intro no
          rw [Bool.eq_false_iff.mpr (mt see.mp no)]
          rfl
      · exact iff_of_true rfl trivial

/-- Absence of a ban permits the full set. Absence of a seed permits
the empty set. With both present the two-row sample has no further row. -/
theorem pairs : Horn.samples (yes P φ) (rows P) 2 := by
  intro S _ bound
  by_cases ban : ∃ r ∈ S, kind r = .ban
  · by_cases seed : ∃ r ∈ S, kind r = .seed
    · obtain ⟨u,hu,eq⟩ := seed
      obtain ⟨v,hv,eq'⟩ := ban
      have diff : u ≠ v := by
        rintro rfl
        rw [eq] at eq'
        contradiction
      have sub : {u,v} ⊆ S := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
      have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair diff];exact bound)
      refine ⟨{false},?_⟩
      intro r hr
      rw [←e,Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl
      · rw [law,eq];simp [Clause.holds]
      · rw [law,eq'];simp [Clause.holds]
    · refine ⟨∅,?_⟩
      intro r hr
      rw [law]
      cases h : kind r with
      | seed => exact (seed ⟨r,hr,h⟩).elim
      | _ => simp [Clause.holds]
  · refine ⟨Finset.univ,?_⟩
    intro r hr
    rw [law]
    cases h : kind r with
    | ban => exact (ban ⟨r,hr,h⟩).elim
    | _ => simp [Clause.holds]

def tagged (tag t q i w o : ℕ) (out work : Γ) : Bits :=
  Nat.toBits 2 tag ++ Nat.toBits 35 t ++ Nat.toBits 35 q ++ Nat.toBits 35 i ++
  Nat.toBits 35 w ++ Nat.toBits 35 o ++ keepAddressBits 35 (.out 1) ++
  keepAddressBits 35 (.work 1) ++ initialValueBits out ++ initialValueBits work ++
  initialValueBits work ++ initialValueBits out

def initRow := tagged 0 0 0 0 0 0 .blank .blank
def banRow := tagged 2 2 2 2 1 1 .one .one
def triple : Finset Bits := {initRow,Neighbor.record 2,banRow}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem decoded :
    kind initRow = .seed ∧ kind (Neighbor.record 2) = .keep false true ∧ kind banRow = .ban := by
  decide +kernel

theorem proper_lengths : ∀ r ∈ triple, r ∈ rows P := by
  intro r h
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at h
  change r.length = trialBitLength 2 35
  rcases h with rfl|rfl|rfl
  · simp [initRow,tagged,Nat.length_toBits,address_size,val_size,trialBitLength]
  · exact Neighbor.length 2
  · simp [banRow,tagged,Nat.length_toBits,address_size,val_size,trialBitLength]

theorem obstruction : ¬∃ a, Horn.obey (yes P φ) triple a := by
  rintro ⟨a,ok⟩
  have holds {r : Bits} {c : Clause} (e : kind r = c) (mem : r ∈ triple) : c.holds a := by
    rw [←e]
    exact (law r a).mp (ok r mem)
  have one : false ∈ a := holds decoded.1 (Finset.mem_insert_self _ _)
  have step : false ∈ a → true ∈ a :=
    holds decoded.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have no : true ∉ a := holds decoded.2.2
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact no (step one)

theorem exactly_three : triple.card = 3 := by
  have big : ¬triple.card ≤ 2 := fun le => obstruction (pairs triple proper_lengths le)
  have a := Finset.card_insert_le initRow ({Neighbor.record 2,banRow} : Finset Bits)
  have b := Finset.card_insert_le (Neighbor.record 2) ({banRow} : Finset Bits)
  rw [Finset.card_singleton] at b
  unfold triple at big ⊢
  omega

theorem cutoff (n : ℕ) : Horn.samples (yes P φ) (rows P) n ↔ n ≤ 2 := by
  constructor
  · intro ok
    by_contra! lt
    exact obstruction (ok triple proper_lengths (by rw [exactly_three];omega))
  · exact fun le S sub h => pairs S sub (h.trans le)

theorem impossible : ¬coherent P φ := by
  rw [helly,cutoff]
  decide

/-- Same description, input, checker and deadline. Only the one-bit
observation restriction is responsible for this obstruction. -/
theorem tight :
    trialBitLength 2 P.w = 257 ∧
    Horn.samples (yes P φ) (rows P) 2 ∧ ¬coherent P φ ∧
    (Neighbor.code 35).encode.length = 3644 ∧ Neighbor.paid false ∧
    (∀ r ∈ rows P, Neighbor.verify false (Neighbor.code 35) r = true) ∧
    Original Neighbor.yesPkg Calibration.width Neighbor.body (Neighbor.pkt false) := by
  have good := Elevator.History.correct_of_time Neighbor.timed
  have paid := (Neighbor.paid_iff false).mpr good
  exact ⟨rfl,pairs,impossible,Neighbor.contrast.1,paid,fun r l => paid.2 r l,
    (Neighbor.reinforce false good).2.2⟩

end
end CoastlineQ.Quant.Tight
#print axioms CoastlineQ.Quant.Tight.law
#print axioms CoastlineQ.Quant.Tight.decoded
#print axioms CoastlineQ.Quant.Tight.cutoff
#print axioms CoastlineQ.Quant.Tight.tight
