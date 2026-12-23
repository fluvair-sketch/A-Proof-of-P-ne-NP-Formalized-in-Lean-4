import PNPBlueprint.SingleClockFiniteRowEnumeration
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity

/-- A finite Boolean all-loop, charging every scheduled iteration. The
Boolean result uses ordinary conjunction; the counter never relies on
short-circuit assumptions. -/
def meterAll {α : Type} (f : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true,0)
  | x::xs =>
    let r := f x
    let s := meterAll f xs
    (r.1 && s.1, r.2+s.2)

theorem meterAll_result {α : Type} (f : α → Bool × Nat) (xs : List α) :
    (meterAll f xs).1 = xs.all (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [meterAll, ih]

theorem meterAll_bound {α : Type} (f : α → Bool × Nat) (xs : List α) (u : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ u) :
    (meterAll f xs).2 ≤ xs.length * u := by
  induction xs with
  | nil => simp [meterAll]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (fun z hz => hf z (by simp [hz]))
    simp only [meterAll,List.length_cons,Nat.succ_mul]
    omega

def meterKeep {k : Nat} (P : (Fin k → Fin k ⊕ Bool) → Bool) (rowCost : Nat) :
    Bool × Nat :=
  meterAll (fun p : Fin (k+2) =>
    let r := meterAll (fun q : Fin (k+2) =>
      if p < q then (P (fun i => slot (skipTwo p q i)),1+rowCost) else (true,1))
      (List.finRange (k+2))
    (r.1,r.2+1)) (List.finRange (k+2))

theorem meterKeep_result {k : Nat} (P : (Fin k → Fin k ⊕ Bool) → Bool) (u : Nat) :
    (meterKeep P u).1 = testAllKeep P := by
  simp only [meterKeep,testAllKeep,meterAll_result]
  apply congrArg (List.all (List.finRange (k+2)))
  funext p
  apply congrArg (List.all (List.finRange (k+2)))
  funext q
  split <;> rfl

theorem meterKeep_bound {k : Nat} (P : (Fin k → Fin k ⊕ Bool) → Bool) (u : Nat) :
    (meterKeep P u).2 ≤ (k+2)*((k+2)*(1+u)+1) := by
  unfold meterKeep
  have outer := meterAll_bound (fun p : Fin (k+2) =>
    let r := meterAll (fun q : Fin (k+2) =>
      if p < q then (P (fun i => slot (skipTwo p q i)),1+u) else (true,1))
      (List.finRange (k+2))
    (r.1,r.2+1)) (List.finRange (k+2)) ((k+2)*(1+u)+1)
  rw [List.length_finRange] at outer
  apply outer
  intro p _
  simp only [Prod.snd]
  apply Nat.add_le_add_right
  have inner := meterAll_bound (fun q : Fin (k+2) =>
    if p < q then (P (fun i => slot (skipTwo p q i)),1+u) else (true,1))
    (List.finRange (k+2)) (1+u)
  rw [List.length_finRange] at inner
  apply inner
  intro q _
  split <;> simp

/-- An exact-step probe with a count of attempted stock `TM.step` calls.
Early halt returns none and never spends remaining fuel. -/
def meterProbe (tm : TM 1) : Nat → Cfg 1 tm.Q → Option (Cfg 1 tm.Q) × Nat
  | 0,c => (some c,0)
  | t+1,c => match tm.step c with
    | none => (none,1)
    | some p => let r := meterProbe tm t p; (r.1,r.2+1)

theorem meterProbe_result (tm : TM 1) (t : Nat) (c : Cfg 1 tm.Q) :
    (meterProbe tm t c).1 = probeExact tm t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [meterProbe,probeExact]
    cases h : tm.step c <;> simp [h,ih]

theorem meterProbe_bound (tm : TM 1) (t : Nat) (c : Cfg 1 tm.Q) :
    (meterProbe tm t c).2 ≤ t := by
  induction t generalizing c with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    simp only [meterProbe]
    split
    · omega
    · exact Nat.add_le_add_right (ih _) 1


/-- Scheduled short-predicate accounting. One credit pays for an address,
symbol, or bounded-width scalar primitive; eval pays for one witness
evaluation. This separates evaluator realization from control-flow costs. -/
def meterTrial {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d : Nat)
    (A : BoolInv k tm.Q) (credit eval : Nat) : Trial k tm.Q → Bool × Nat :=
  fun row =>
  haveI : DecidableEq tm.Q := tm.decEq
  let s := k+2
  let basis := (2*s*s+4*s+10)*credit
  match row with
  | .initial a =>
    if distinctB a then (A 0 (viewMeta c) a (fun i => viewCell c (a i)),basis+eval)
    else (true,basis)
  | .closure t m a v =>
    let addr := extendAddr m a
    let wr := v (.inr false)
    let or := v (.inr true)
    if t < d ∧ m.state ≠ tm.qhalt ∧ distinctB a ∧ consistentB addr v then
      let r := meterKeep (fun f =>
        let a' := fun i => addr (f i)
        if distinctB a' then A t m a' (fun i => v (f i)) else true)
        ((s*s+4*s+8)*credit+eval)
      if r.1 then
        (A (t+1) (nextMeta tm c.input.cells m wr or) a
          (fun i => nextCell tm c.input.cells m wr or (a i) (v (.inl i))),basis+r.2+eval)
      else (true,basis+r.2)
    else (true,basis)
  | .forbid t m a v =>
    if t ≤ d ∧ m.state = tm.qhalt ∧ distinctB a ∧ dangerB a v then
      (!(A t m a v),basis+eval)
    else (true,basis)

theorem meterTrial_result {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d : Nat)
    (A : BoolInv k tm.Q) (u e : Nat) (r : Trial k tm.Q) :
    (meterTrial tm c d A u e r).1 = testTrial tm c d A r := by
  cases r <;> simp only [meterTrial,testTrial]
  · split <;> rfl
  · split
    · rw [meterKeep_result]
      split <;> rfl
    · rfl
  · split <;> rfl

def shortTrialCost (k u e : Nat) : Nat :=
  let s := k+2
  (2*s*s+4*s+10)*u + s*(s*(1+((s*s+4*s+8)*u+e))+1) + e

theorem meterTrial_bound {k : Nat} (tm : TM 1) (c : Cfg 1 tm.Q) (d : Nat)
    (A : BoolInv k tm.Q) (u e : Nat) (r : Trial k tm.Q) :
    (meterTrial tm c d A u e r).2 ≤ shortTrialCost k u e := by
  cases r <;> simp only [meterTrial,shortTrialCost]
  · split <;> omega
  · rename_i t m a v
    split
    · have h := meterKeep_bound
        (k := k) (fun f =>
          let a' := fun i => extendAddr m a (f i)
          if distinctB a' then A t m a' (fun i => v (f i)) else true)
        (((k+2)*(k+2)+4*(k+2)+8)*u+e)
      dsimp only at h
      split <;> omega
    · omega
  · split <;> omega

/-- Finite raw driver. Malformed challenges pass; a failed exact native
checkpoint probe rejects the proposed witness, even on malformed rows.
The resolved probe can be hoisted and reused without changing semantics. -/
def meterRawRow {k : Nat} (raw : TMDesc) (c : Cfg 1 raw.toTM.Q) (d w : Nat)
    (A : BoolInv k raw.toTM.Q) (u e : Nat) (z : List Bool) : Bool × Nat :=
  let parseCost := (z.length+1)*(trialBitLength k w+1)*u
  match decodeTrialBits (k := k) w (nativeTrialDecodeState raw) z with
  | none => (true,parseCost)
  | some row => let v := meterTrial raw.toTM c d A u e row; (v.1,parseCost+v.2)

theorem meterRawRow_result {k : Nat} (raw : TMDesc) (c : Cfg 1 raw.toTM.Q) (d w : Nat)
    (A : BoolInv k raw.toTM.Q) (u e : Nat) (z : List Bool) :
    (meterRawRow raw c d w A u e z).1 = testTrialBits raw.toTM c d w (nativeTrialDecodeState raw) A z := by
  cases hdec : decodeTrialBits (k := k) w (nativeTrialDecodeState raw) z with
  | none => simp [meterRawRow,testTrialBits,hdec]
  | some row => simpa [meterRawRow,testTrialBits,hdec] using meterTrial_result raw.toTM c d A u e row

theorem meterRawRow_bound {k : Nat} (raw : TMDesc) (c : Cfg 1 raw.toTM.Q) (d w : Nat)
    (A : BoolInv k raw.toTM.Q) (u e : Nat) (z : List Bool) :
    (meterRawRow raw c d w A u e z).2 ≤
      (z.length+1)*(trialBitLength k w+1)*u + shortTrialCost k u e := by
  cases hdec : decodeTrialBits (k := k) w (nativeTrialDecodeState raw) z with
  | none => simp [meterRawRow,hdec]
  | some row =>
    have h := Nat.add_le_add_left (meterTrial_bound raw.toTM c d A u e row)
      ((z.length+1)*(trialBitLength k w+1)*u)
    simpa [meterRawRow,hdec] using h

def nativeRawDriver {k : Nat} (raw : TMDesc) (start : Cfg 1 raw.toTM.Q) (fuel d w : Nat)
    (A : BoolInv k raw.toTM.Q) (probeCredit rowCredit eval : Nat) (z : List Bool) : Bool × Nat :=
  let p := meterProbe raw.toTM fuel start
  match p.1 with
  | none => (false,p.2*probeCredit)
  | some c =>
      let r := meterRawRow raw c d w A rowCredit eval z
      (r.1,p.2*probeCredit+r.2)

theorem nativeRawDriver_result {k : Nat} (raw : TMDesc) (start : Cfg 1 raw.toTM.Q)
    (fuel d w : Nat) (A : BoolInv k raw.toTM.Q) (p u e : Nat) (z : List Bool) :
    (nativeRawDriver raw start fuel d w A p u e z).1 =
      match probeExact raw.toTM fuel start with
      | none => false
      | some c => testTrialBits raw.toTM c d w (nativeTrialDecodeState raw) A z := by
  cases hpr : (meterProbe raw.toTM fuel start).1 with
  | none =>
    have h := (meterProbe_result raw.toTM fuel start).symm.trans hpr
    simp [nativeRawDriver,hpr,h]
  | some c =>
    have h := (meterProbe_result raw.toTM fuel start).symm.trans hpr
    simpa [nativeRawDriver,hpr,h] using meterRawRow_result raw c d w A u e z

theorem nativeRawDriver_bound {k : Nat} (raw : TMDesc) (start : Cfg 1 raw.toTM.Q)
    (fuel d w : Nat) (A : BoolInv k raw.toTM.Q) (p u e : Nat) (z : List Bool) :
    (nativeRawDriver raw start fuel d w A p u e z).2 ≤
      fuel*p + (z.length+1)*(trialBitLength k w+1)*u + shortTrialCost k u e := by
  have hp := Nat.mul_le_mul_right p (meterProbe_bound raw.toTM fuel start)
  cases hpr : (meterProbe raw.toTM fuel start).1 with
  | none =>
    simp only [nativeRawDriver,hpr,Prod.snd]
    omega
  | some c =>
    have hr := meterRawRow_bound raw c d w A u e z
    simp only [nativeRawDriver,hpr,Prod.snd]
    omega

/-- Input size parameters for a conservative list-based word implementation.
All lengths are for the actual compact representation, not the length of
a virtual zero-padded tape. These are credit functions, not a TM proof. -/
structure DriverLengths where
  descBits : Nat
  probeSteps : Nat
  initialCells : Nat
  indexBits : Nat
  circuitBits : Nat

def DriverLengths.probeCredit (s : DriverLengths) : Nat :=
  (s.descBits+s.probeSteps+s.initialCells+s.indexBits+1)^4

def DriverLengths.rowCredit (s : DriverLengths) : Nat :=
  (s.descBits+s.probeSteps+s.initialCells+s.indexBits+1)^4

def DriverLengths.evalCredit (s : DriverLengths) : Nat :=
  (s.circuitBits+s.indexBits+1)^4

/-- Explicit multivariate polynomial for the scheduled abstract runner.
No cost depends on the numeric deadline beyond bounded register widths.
The single probe appears additively, not inside the ordered-pair loop. -/
def totalDriverCredit (s : DriverLengths) (k trialBits : Nat) : Nat :=
  s.probeSteps*s.probeCredit +
    (trialBits+1)*(trialBitLength k s.indexBits+1)*s.rowCredit +
    shortTrialCost k s.rowCredit s.evalCredit

theorem nativeRawDriver_credit {k : Nat} (raw : TMDesc) (start : Cfg 1 raw.toTM.Q)
    (s : DriverLengths) (d : Nat) (A : BoolInv k raw.toTM.Q) (z : List Bool) :
    (nativeRawDriver raw start s.probeSteps d s.indexBits A
      s.probeCredit s.rowCredit s.evalCredit z).2 ≤ totalDriverCredit s k z.length :=
  nativeRawDriver_bound raw start s.probeSteps d s.indexBits A
    s.probeCredit s.rowCredit s.evalCredit z

/-- Real-machine link: for the exact checkpoint, sufficient metered raw
tests rule out the halt bit on every true residual run within the deadline. -/
theorem nativeRawDriver_rejects {k : Nat} (raw : TMDesc)
    (start c f : Cfg 1 raw.toTM.Q) (fuel B d n : Nat) (A : BoolInv k raw.toTM.Q)
    (p u e : Nat) (hk : 0 < k) (hkB : k ≤ B+d) (hm : metaAtMost B (viewMeta c))
    (probe : raw.toTM.reachesIn fuel start c) (hr : raw.toTM.reachesIn n c f)
    (ht : n ≤ d) (hf : raw.toTM.halted f)
    (valid : ∀ z : List Bool, z.length = trialBitLength k (nativeTrialWidth raw B d) →
      (nativeRawDriver raw start fuel d (nativeTrialWidth raw B d) A p u e z).1 = true) :
    f.output.cells 1 ≠ Γ.one := by
  apply nativeBoundedRawTrial_rejects raw c f B d n A hk hkB hm hr ht hf
  intro z hz
  have h := valid z hz
  rw [nativeRawDriver_result,(probeExact_iff _ _ _ _).mpr probe] at h
  exact h

#print axioms meterKeep_result
#print axioms meterKeep_bound
#print axioms meterProbe_bound
#print axioms meterTrial_bound
#print axioms nativeRawDriver_result
#print axioms nativeRawDriver_credit
#print axioms nativeRawDriver_rejects


/-- Count candidate entries actually examined by the native descriptor
lookup. The table is scanned in its existing order, not the state space.
The default transition is exactly the stock miss branch. -/
def meterFind {α : Type} (ok : α → Bool) : List α → Option α × Nat
  | [] => (none,0)
  | a::as => if ok a then (some a,1) else
      let r := meterFind ok as
      (r.1,r.2+1)

theorem meterFind_result {α : Type} (ok : α → Bool) (xs : List α) :
    (meterFind ok xs).1 = xs.find? ok := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : ok a <;> simp [meterFind,List.find?,h,ih]

theorem meterFind_bound {α : Type} (ok : α → Bool) (xs : List α) :
    (meterFind ok xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    cases h : ok a <;> simp [meterFind,h] <;> omega

def meterNativeLookup (raw : TMDesc) (q : Nat) (si sw so : Γ) : DescAct × Nat :=
  let t := meterFind (fun e : DescEntry => e.q == q && e.si == si && e.sw == sw && e.so == so) raw.entries
  let a := t.1.map (fun e => e.act)
  (a.getD (raw.defaultAct sw so),t.2)

theorem meterNativeLookup_result (raw : TMDesc) (q : Nat) (si sw so : Γ) :
    (meterNativeLookup raw q si sw so).1 = raw.lookup q si sw so := by
  unfold meterNativeLookup TMDesc.lookup
  simp only [meterFind_result]
  cases h : raw.entries.find? (fun e => e.q == q && e.si == si && e.sw == sw && e.so == so) <;> rfl

theorem meterNativeLookup_bound (raw : TMDesc) (q : Nat) (si sw so : Γ) :
    (meterNativeLookup raw q si sw so).2 ≤ raw.entries.length :=
  meterFind_bound _ _

#print axioms meterNativeLookup_result
#print axioms meterNativeLookup_bound

end PNPBlueprint.FixedAlternation.NativeSafety
