import QuantHorn
import ThirdNative
import CoastBoundary

/-! The abstract implication property on the *actual* decoded rows,
with no restriction to reachable configurations or to a training set.
The old ordered pairs in a KEEP all see the same valuation. -/
namespace CoastlineQ.Quant
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

structure Packet where
  D : TMDesc
  w : ℕ
  d : ℕ
  cfg : Cfg 1 D.toTM.Q
  state : ℕ → Option D.toTM.Q

variable {α : Type} (P : Packet) (φ : Bits → α)
def value (a : Finset α) (x : Bits) : Bool := decide (φ x∈a)
def reader (a : Finset α) : BoolInv 2 P.D.toTM.Q := applyAt P.D P.w (value φ a)
def yes (r : Bits) (a : Finset α) := check P.D P.w P.d P.cfg P.state (value φ a) r=true
def rows := {r : Bits | r.length=trialBitLength 2 P.w}
def negative (r : Bits) : Prop :=
  match decodeTrialBits (k:=2) P.w P.state r with
  | some (.forbid ..) => True
  | _ => False
def left := {r | r∈rows P ∧ ¬negative P r}
def right := {r | r∈rows P ∧ negative P r}
def coherent := Horn.solves (yes P φ) (left P) (right P)

theorem union : left P ∪ right P=rows P := by
  ext r;simp only [Set.mem_union,left,right,Set.mem_ofPred_eq];tauto

theorem same (a : Finset α) (r : Bits) :
    yes P φ r a ↔ testTrialBits P.D.toTM P.cfg P.d P.w P.state (reader P φ a) r=true := Iff.rfl

theorem read (a : Finset α) (t : ℕ) (m : Meta P.D.toTM.Q)
    (k : Addr) (v : Ink) :
    reader P φ a t m k v=true ↔ φ (query P.D P.w t m k v)∈a := decide_eq_true_iff

theorem monotone {a b : Finset α} (sub : a⊆b)
    (t : ℕ) (m : Meta P.D.toTM.Q) (k : Addr) (v : Fin 2 ⊕ Bool → Γ)
    (s : NativeJoin.prior (reader P φ a) t m k v=true) :
    NativeJoin.prior (reader P φ b) t m k v=true := by
  have e : NativeJoin.meet (reader P φ a) (reader P φ b)=reader P φ a := by
    funext u h xs ys
    rw [NativeJoin.meet]
    cases l : reader P φ a u h xs ys with
    | false => rfl
    | true =>
      have b' := (read P φ b u h xs ys).mpr (sub ((read P φ a u h xs ys).mp l))
      rw [b'];rfl
  have eq := NativeJoin.prior_meet (reader P φ a) (reader P φ b) t m k v
  rw [e,s] at eq
  exact (Bool.and_eq_true _ _).mp eq.symm |>.2

theorem grows : Horn.grows (yes P φ) (left P) := by
  intro r h a bad
  have no := h.2
  unfold negative at no
  have detail (b : Finset α) := same P φ b r
  simp only [testTrialBits] at detail
  cases dr : decodeTrialBits (k:=2) P.w P.state r with
  | none => exact (bad ((detail _).mpr (by rw [dr]))).elim
  | some z =>
    simp only [dr] at no detail
    cases z with
    | forbid => exact (no trivial).elim
    | initial k =>
      let y := query P.D P.w 0 (viewMeta P.cfg) k (fun i => viewCell P.cfg (k i))
      have law (b : Finset α) : yes P φ r b ↔ (distinctB k=true → φ y∈b) := by
        rw [detail]
        simp only [testTrial]
        split
        · rename_i g
          simpa only [g,true_implies] using (read P φ b 0 (viewMeta P.cfg) k (fun i => viewCell P.cfg (k i)))
        · rename_i g
          simp [g]
      have reject := mt (law a).mpr bad
      push Not at reject
      exact ⟨_,reject.2,fun b _ v => (law b).mp v reject.1⟩
    | closure t m k v =>
      let f := v (.inr false)
      let g := v (.inr true)
      let postM := nextMeta P.D.toTM P.cfg.input.cells m f g
      let xs := fun i => nextCell P.D.toTM P.cfg.input.cells m f g (k i) (v (.inl i))
      let y := query P.D P.w (t+1) postM k xs
      let active := t<P.d ∧ m.state≠P.D.toTM.qhalt ∧ distinctB k=true ∧
        consistentB (extendAddr m k) v=true
      have law (b : Finset α) :
          yes P φ r b ↔ (active → NativeJoin.prior (reader P φ b) t m k v=true → φ y∈b) := by
        rw [detail]
        change (if active then if NativeJoin.prior (reader P φ b) t m k v
          then reader P φ b (t+1) postM k xs else true else true)=true ↔ _
        by_cases q : active <;> by_cases p : NativeJoin.prior (reader P φ b) t m k v=true <;>
          simp [q,p,read,y]
      have reject := mt (law a).mpr bad
      push Not at reject
      exact ⟨_,reject.2.2,fun b sub v' => (law b).mp v' reject.1
        (monotone _ _ sub _ _ _ _ reject.2.1)⟩

theorem down : Horn.down (yes P φ) (right P) := by
  intro r h a b sub ok
  have ban := h.2
  unfold negative at ban
  rw [same,testTrialBits] at ok ⊢
  cases dr : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [dr] at ban ok
    cases z with
    | initial => exact ban.elim
    | closure => exact ban.elim
    | forbid t m k v =>
      simp only [testTrial] at ok ⊢
      split
      · rename_i g
        rw [ite_eq_left g] at ok
        cases e : reader P φ a t m k v with
        | false => rfl
        | true =>
          have b' := (read P φ b t m k v).mpr (sub ((read P φ a t m k v).mp e))
          rw [b'] at ok
          contradiction
      · rfl

theorem helly [Fintype α] :
    coherent P φ ↔ Horn.samples (yes P φ) (rows P) (Fintype.card α+1) := by
  rw [coherent,Horn.helly (grows P φ) (down P φ),union]

theorem exchange [Fintype α] :
    ∃ S : Finset Bits, (∀ r∈S, r∈left P) ∧ S.card≤Fintype.card α ∧
    (coherent P φ ↔ ∀ r∈right P, ∃ b, Horn.obey (yes P φ) S b ∧ yes P φ r b) := by
  obtain ⟨S,a,h,t,g⟩ := Horn.universal (grows P φ)
  exact ⟨S,h.1.1,t,g _ (down P φ)⟩

end
end CoastlineQ.Quant
#print axioms CoastlineQ.Quant.grows
#print axioms CoastlineQ.Quant.down
#print axioms CoastlineQ.Quant.helly
#print axioms CoastlineQ.Quant.exchange
