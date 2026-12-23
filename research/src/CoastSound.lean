import CoastDecoder

/-! Bounded row soundness in the actual finite wire and trial formats.
The private symbol decoder is repeated with its original four equations
because private names are local to their Lean module. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode

/- Source: SingleClockFiniteRowEnumeration.lean, lines 363–367
   Original bodies, local namespace. -/
private def valueSymbol : Nat → Γ
  | 0 => .zero
  | 1 => .one
  | 2 => .blank
  | _ => .start

/- Source: SingleClockFiniteRowEnumeration.lean, lines 415–538
   Original bodies, local namespace. -/
def trialAtMost {k : Nat} {Q : Type} (B d : Nat) : Trial k Q → Prop
  | .initial a => ∀ i, addressAtMost (B+d) (a i)
  | .closure t m a _ => t < d ∧ metaAtMost (B+t) m ∧
      ∀ i, addressAtMost (B+d) (a i)
  | .forbid t m a _ => t ≤ d ∧ metaAtMost (B+t) m ∧
      ∀ i, addressAtMost (B+d) (a i)

private theorem moveIndex_le (p : Nat) (s : Dir3) : moveIndex p s ≤ p+1 := by
  cases s <;> simp [moveIndex] <;> omega

private theorem realStep_metaBound {tm : TM 1} {c cf : Cfg 1 tm.Q}
    (hs : tm.step c = some cf) {B : Nat} (hb : metaAtMost B (viewMeta c)) :
    metaAtMost (B+1) (viewMeta cf) := by
  obtain ⟨_,h,_⟩ := exactLocalStep hs rfl
  rw [h]
  rcases hb with ⟨hi,hw,ho⟩
  exact ⟨(moveIndex_le _ _).trans (by omega),
    (moveIndex_le _ _).trans (by omega),(moveIndex_le _ _).trans (by omega)⟩

/-- Finite bounded challenge set suffices for the real trace; head radius is
proved inductively from the actual step, not assumed for abstract rows. -/
theorem boundedTaggedTrial_rejects {k : Nat} (tm : TM 1) (c f : Cfg 1 tm.Q)
    (B d n : Nat) (A : BoolInv k tm.Q)
    (hk : 0 < k) (hkB : k ≤ B+d) (hm : metaAtMost B (viewMeta c))
    (hr : tm.reachesIn n c f) (htime : n ≤ d) (hf : tm.halted f)
    (valid : ∀ x : Trial k tm.Q, trialAtMost B d x → testTrial tm c d A x = true) :
    f.output.cells 1 ≠ Γ.one := by
  let Safe (t : Nat) (q : Cfg 1 tm.Q) :=
    metaAtMost (B+t) (viewMeta q) ∧ q.input.cells = c.input.cells ∧
    ∀ a : Fin k → Writable, (∀ i, addressAtMost (B+d) (a i)) →
      Function.Injective a → A t (viewMeta q) a (fun i => viewCell q (a i)) = true
  have hstep {t : Nat} {p q : Cfg 1 tm.Q}
      (h : tm.step p = some q) (ht : t < d) (hp : Safe t p) : Safe (t+1) q := by
    obtain ⟨hi,hm',hcell⟩ := exactLocalStep h hp.2.1
    refine ⟨by simpa [Nat.add_assoc] using realStep_metaBound h hp.1,hi,?_⟩
    intro a ha hdist
    let row := extendAddr (viewMeta p) a
    let v : Fin k ⊕ Bool → Γ := fun x => viewCell p (row x)
    have hrow (j : Fin k ⊕ Bool) : addressAtMost (B+d) (row j) := by
      rcases j with i|b
      · exact ha i
      · rcases hp.1 with ⟨_,hw,ho⟩
        cases b
        · exact hw.trans (Nat.add_le_add_left (by omega) B)
        · exact ho.trans (Nat.add_le_add_left (by omega) B)
    have hC : Consistent row v := fun i j hij => congrArg (viewCell p) hij
    have hD := (distinctB_correct a).mpr hdist
    have hA := (consistentB_correct _ _).mpr hC
    have hall : testAllKeep (fun g =>
        if distinctB (fun i => row (g i)) then
          A t (viewMeta p) (fun i => row (g i)) (fun i => v (g i)) else true) = true := by
      apply (testAllKeep_iff _).mpr
      intro O ho
      split
      · next hJ => exact hp.2.2 _ (fun i => hrow _) ((distinctB_correct _).mp hJ)
      · rfl
    have hs := tm.state_ne_qhalt_of_step h
    have hcheck := valid (.closure t (viewMeta p) a v) ⟨ht,hp.1,ha⟩
    simp only [testTrial] at hcheck
    rw [if_pos (show t < d ∧ (viewMeta p).state ≠ tm.qhalt ∧ distinctB a ∧ consistentB row v
      from ⟨ht,hs,hD,hA⟩),if_pos hall] at hcheck
    have he : (fun i => viewCell q (a i)) =
        fun i => nextCell tm c.input.cells (viewMeta p) (v (.inr false)) (v (.inr true))
          (a i) (v (.inl i)) := funext (fun i => hcell (a i))
    rw [hm',he]
    exact hcheck
  have hinit : Safe 0 c := by
    refine ⟨by simpa using hm,rfl,?_⟩
    intro a ha hinj
    have hc := valid (.initial a) ha
    simpa [testTrial,(distinctB_correct _).mpr hinj] using hc
  have hprop {p q : Cfg 1 tm.Q} {u : Nat} (hh : tm.reachesIn u p q) :
      ∀ t, t+u ≤ d → Safe t p → Safe (t+u) q := by
    induction hh with
    | zero => intro t _ h; simpa using h
    | @step p mid u q he _ ih =>
      intro t ht h
      have h' := ih (t+1) (by omega) (hstep he (by omega) h)
      rw [show t + (u+1) = (t+1) + u by omega]
      exact h'
  have hs : Safe n f := by simpa using hprop hr 0 (by omega) hinit
  let a : Fin k → Writable := fun i => .out (i.val+1)
  let v : Fin k → Γ := fun i => viewCell f (a i)
  have ha (i : Fin k) : addressAtMost (B+d) (a i) := by
    have hlt := i.isLt
    change i.val+1 ≤ B+d
    omega
  have hinj : Function.Injective a := by
    intro i j e
    apply Fin.ext
    have := Writable.out.inj e
    omega
  intro hbit
  have hD := (distinctB_correct a).mpr hinj
  have hbad := (dangerB_correct a v).mpr ⟨⟨0,hk⟩,rfl,hbit⟩
  have hb := valid (.forbid n (viewMeta f) a v) ⟨htime,hs.1,ha⟩
  have hhalt : (viewMeta f).state = tm.qhalt := hf
  have hT : A n (viewMeta f) a v = true := hs.2.2 a ha hinj
  simp only [testTrial] at hb
  rw [if_pos (show n ≤ d ∧ (viewMeta f).state = tm.qhalt ∧ distinctB a ∧ dangerB a v
    from ⟨htime,hhalt,hD,hbad⟩), hT] at hb
  exact Bool.noConfusion hb

/-- Exactly the remaining serialization condition: every legal bounded
typed trial has a bit spelling. This is distinct from native time cost
and from availability of a small proof circuit. -/
def TrialCodecCovers {k : Nat} {Q : Type} (B d width : Nat)
    (state : Nat → Option Q) : Prop :=
  ∀ r : Trial k Q, trialAtMost B d r → ∃ z,
    z.length = trialBitLength k width ∧ decodeTrialBits width state z = some r

theorem boundedRawTrial_rejects {k : Nat} (tm : TM 1) (c f : Cfg 1 tm.Q)
    (B d n width : Nat) (A : BoolInv k tm.Q) (state : Nat → Option tm.Q)
    (hk : 0 < k) (hkB : k ≤ B+d) (hm : metaAtMost B (viewMeta c))
    (hr : tm.reachesIn n c f) (htime : n ≤ d) (hf : tm.halted f)
    (codec : TrialCodecCovers (k := k) B d width state)
    (valid : ∀ z : List Bool, z.length = trialBitLength k width →
      testTrialBits tm c d width state A z = true) : f.output.cells 1 ≠ Γ.one := by
  apply boundedTaggedTrial_rejects tm c f B d n A hk hkB hm hr htime hf
  intro r hr
  obtain ⟨z,hlen,hdec⟩ := codec r hr
  rw [← testTrialBits_valid _ _ _ _ _ _ _ _ hdec]
  exact valid z hlen


/- Source: SingleClockFiniteRowEnumeration.lean, lines 551–786
   Closure proof uses congruence for the local private decoder. -/
private def trialBlocks {α : Type} : (n : Nat) → (Fin n → List α) → List α
  | 0, _ => []
  | n+1, f => f 0 ++ trialBlocks n (fun i => f i.succ)

private theorem trialBlocks_length {α : Type} {n w : Nat} (f : Fin n → List α)
    (h : ∀ i, (f i).length = w) :
    (trialBlocks n f).length = n*w := by
  induction n with
  | zero => simp [trialBlocks]
  | succ n ih =>
    simp [trialBlocks,h,ih (fun i => f i.succ) (fun i => h i.succ),Nat.succ_mul,Nat.add_comm]

private theorem drop_trialBlock {α : Type} {n w : Nat} (f : Fin n → List α)
    (h : ∀ i, (f i).length = w) (i : Fin n) :
    ∃ s, (trialBlocks n f).drop (i.val*w) = f i ++ s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨trialBlocks n (fun i => f i.succ),by simp [trialBlocks]⟩
    · obtain ⟨s,hs⟩ := ih (fun j => f j.succ) (fun j => h j.succ) j
      refine ⟨s,?_⟩
      have hoff : j.succ.val*w = (f 0).length + j.val*w := by simp [h,Nat.succ_mul,Nat.add_comm]
      rw [hoff, ← List.drop_drop]
      simpa only [trialBlocks,List.drop_left] using hs

private theorem drop_with_prefix {α : Type} (xs ys : List α) (p : Nat) :
    (xs ++ ys).drop (xs.length+p) = ys.drop p := by
  rw [← List.drop_drop, List.drop_left]

private theorem drop_trialBlock_at {α : Type} {n w : Nat} (pre post : List α)
    (f : Fin n → List α) (h : ∀ i, (f i).length = w) (i : Fin n) :
    ∃ s, (pre ++ trialBlocks n f ++ post).drop (pre.length+i.val*w) = f i ++ s := by
  obtain ⟨s,hs⟩ := drop_trialBlock f h i
  rw [List.append_assoc, drop_with_prefix]
  rw [List.drop_append_of_le_length (by rw [trialBlocks_length f h]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt i.isLt)), hs,List.append_assoc]
  exact ⟨_,rfl⟩

private theorem take_of_block {α : Type} {z x s : List α} {p w : Nat}
    (h : z.drop p = x ++ s) (hw : x.length = w) : (z.drop p).take w = x := by
  rw [h,List.take_append_of_le_length (by omega),← hw,List.take_length]

private theorem bit_of_address_block {z s : List Bool} {p w n : Nat} {b : Bool}
    (h : z.drop p = (b :: Nat.toBits w n) ++ s) :
    (z[p]?.getD false) = b := by
  have ha := congrArg (fun q : List Bool => q[0]?) h
  have hb : z[p]? = some b := by simpa using ha
  simp [hb]
private def addrNumber : Writable → Nat
  | .work n | .out n => n

private def addrTag : Writable → Bool
  | .work _ => false
  | .out _ => true

private def symbolNumber : Γ → Nat
  | .zero => 0
  | .one => 1
  | .blank => 2
  | .start => 3

private def spellRawTrial {k : Nat} (w tag : Nat) (h : Fin 5 → Nat)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ) : List Bool :=
  Nat.toBits 2 tag ++ trialBlocks 5 (fun i => Nat.toBits w (h i)) ++
    trialBlocks k (fun i => addrTag (a i) :: Nat.toBits w (addrNumber (a i))) ++
    trialBlocks (k+2) (fun i => Nat.toBits 2 (symbolNumber (v (slot i))))

private theorem spellRawTrial_readings {k : Nat} (w tag : Nat) (h : Fin 5 → Nat)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (ht : tag < 4) (hh : ∀ i, h i < 2^w) (ha : ∀ i, addrNumber (a i) < 2^w) :
    let z := spellRawTrial w tag h a v
    z.length = trialBitLength k w ∧ readNatField z 0 2 = tag ∧
    (∀ i : Fin 5, readNatField z (2+i.val*w) w = h i) ∧
    (∀ i : Fin k, (z[2+5*w+i.val*(w+1)]?.getD false) = addrTag (a i) ∧
      readNatField z (2+5*w+i.val*(w+1)+1) w = addrNumber (a i)) ∧
    (∀ i, valueSymbol (readNatField z (2+5*w+k*(w+1)+2*rowIndex i) 2) = v i) := by
  dsimp only
  let t := Nat.toBits 2 tag
  let H : Fin 5 → List Bool := fun i => Nat.toBits w (h i)
  let Ar : Fin k → List Bool := fun i => addrTag (a i) :: Nat.toBits w (addrNumber (a i))
  let V : Fin (k+2) → List Bool := fun i => Nat.toBits 2 (symbolNumber (v (slot i)))
  have lt : t.length = 2 := Nat.length_toBits _ _
  have lh (i : Fin 5) : (H i).length = w := Nat.length_toBits _ _
  have la (i : Fin k) : (Ar i).length = w+1 := by simp [Ar,Nat.length_toBits]
  have lv (i : Fin (k+2)) : (V i).length = 2 := Nat.length_toBits _ _
  have hz : spellRawTrial w tag h a v = t ++ trialBlocks 5 H ++ trialBlocks k Ar ++ trialBlocks (k+2) V := rfl
  simp only [hz]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [List.length_append,lt,trialBlocks_length H lh,trialBlocks_length Ar la,
      trialBlocks_length V lv,trialBitLength]
    omega
  · unfold readNatField
    rw [List.drop_zero,show t ++ trialBlocks 5 H ++ trialBlocks k Ar ++ trialBlocks (k+2) V =
      t ++ (trialBlocks 5 H ++ (trialBlocks k Ar ++ trialBlocks (k+2) V)) by simp [List.append_assoc],
      List.take_append_of_le_length (by omega : 2 ≤ t.length),← lt,List.take_length]
    exact Nat.fromBits_toBits ht
  · intro i
    obtain ⟨s,hs⟩ := drop_trialBlock_at t (trialBlocks k Ar ++ trialBlocks (k+2) V) H lh i
    rw [lt,← List.append_assoc] at hs
    unfold readNatField
    rw [take_of_block hs (lh i)]
    exact Nat.fromBits_toBits (hh i)
  · intro i
    obtain ⟨s,hs⟩ := drop_trialBlock_at (t ++ trialBlocks 5 H) (trialBlocks (k+2) V) Ar la i
    rw [List.length_append,lt,trialBlocks_length H lh] at hs
    refine ⟨bit_of_address_block hs,?_⟩
    unfold readNatField
    rw [← List.drop_drop, hs]
    change Nat.fromBits ((Nat.toBits w (addrNumber (a i)) ++ s).take w) = _
    have he : (Nat.toBits w (addrNumber (a i)) ++ s).take w = Nat.toBits w (addrNumber (a i)) :=
      take_of_block (z := Nat.toBits w (addrNumber (a i)) ++ s) (p := 0) (by rfl) (Nat.length_toBits _ _)
    rw [he]
    exact Nat.fromBits_toBits (ha i)
  · intro i
    obtain ⟨s,hs⟩ := drop_trialBlock_at (t ++ trialBlocks 5 H ++ trialBlocks k Ar) [] V lv (index i)
    rw [List.append_nil,List.length_append,List.length_append,lt,trialBlocks_length H lh,
      trialBlocks_length Ar la] at hs
    change _ = _ at hs
    have hi : (index i).val*2 = 2*rowIndex i := by change rowIndex i * 2 = _; omega
    rw [hi] at hs
    rw [readNatField,take_of_block hs (lv (index i))]
    change valueSymbol (Nat.fromBits (Nat.toBits 2 (symbolNumber (v (slot (index i)))))) = v i
    rw [slot_index,Nat.fromBits_toBits (show symbolNumber (v i) < 2^2 by cases v i <;> decide)]
    cases v i <;> rfl
/-- State labels and all bounded coordinates fit the existing raw ABI.
There is no constraint on the circuit witness or the actual machine clock. -/
theorem trialCodecCovers_of_state_and_width {k B d w : Nat} {Q : Type}
    (state : Nat → Option Q) (encodeState : Q → Nat)
    (hs : ∀ q, state (encodeState q) = some q)
    (hq : ∀ q, encodeState q < 2^w) (hb : B+d < 2^w) :
    TrialCodecCovers (k := k) B d w state := by
  have addrFit (a : Fin k → Writable)
      (h : ∀ i, addressAtMost (B+d) (a i)) (i : Fin k) :
      addrNumber (a i) < 2^w := by
    have hi : addrNumber (a i) ≤ B+d := by
      have hh := h i
      cases he : a i <;> simpa [he,addrNumber,addressAtMost] using hh
    omega
  have decodeParts (tag time : Nat) (m : Meta Q) (a : Fin k → Writable)
      (v : Fin k ⊕ Bool → Γ) (ht : tag < 4) (htime : time ≤ d)
      (hm : metaAtMost (B+time) m) (ha : ∀ i, addressAtMost (B+d) (a i)) :
      ∃ z, z.length = trialBitLength k w ∧ readNatField z 0 2 = tag ∧
        readNatField z 2 w = time ∧ readNatField z (2+w) w = encodeState m.state ∧
        readNatField z (2+2*w) w = m.inputHead ∧ readNatField z (2+3*w) w = m.workHead ∧
        readNatField z (2+4*w) w = m.outHead ∧
        (∀ i : Fin k, (if z[2+5*w+i.val*(w+1)]?.getD false then
           Writable.out (readNatField z (2+5*w+i.val*(w+1)+1) w)
         else Writable.work (readNatField z (2+5*w+i.val*(w+1)+1) w)) = a i) ∧
        (∀ i, valueSymbol (readNatField z (2+5*w+k*(w+1)+2*rowIndex i) 2) = v i) := by
    let f : Fin 5 → Nat := fun i =>
      match i.val with
      | 0 => time
      | 1 => encodeState m.state
      | 2 => m.inputHead
      | 3 => m.workHead
      | _ => m.outHead
    have hf (i : Fin 5) : f i < 2^w := by
      rcases hm with ⟨hi,hw,ho⟩
      unfold f
      split <;> first | exact hq _ | omega
    let z := spellRawTrial w tag f a v
    obtain ⟨hl,htg,hh,har,hv⟩ := spellRawTrial_readings w tag f a v ht hf (addrFit a ha)
    refine ⟨z,hl,htg,?_,?_,?_,?_,?_,?_,hv⟩
    · simpa [f] using hh (0 : Fin 5)
    · simpa [f] using hh (1 : Fin 5)
    · exact hh (2 : Fin 5)
    · exact hh (3 : Fin 5)
    · exact hh (4 : Fin 5)
    · intro i
      rw [(har i).1,(har i).2]
      cases a i <;> rfl
  intro r hr
  cases r with
  | initial a =>
    let z := spellRawTrial w 0 (fun _ => 0) a (fun _ => .blank)
    obtain ⟨hl,ht,_,ha,_⟩ := spellRawTrial_readings w 0 (fun _ => 0) a (fun _ => .blank)
      (by decide) (fun _ => Nat.two_pow_pos _) (addrFit a hr)
    refine ⟨z,hl,?_⟩
    change z.length = _ at hl
    change readNatField z 0 2 = _ at ht
    unfold decodeTrialBits
    rw [if_neg (not_ne_iff.mpr hl)]
    dsimp only
    rw [ht]
    change some (Trial.initial (fun i => if z[2+5*w+i.val*(w+1)]?.getD false then
      Writable.out (readNatField z (2+5*w+i.val*(w+1)+1) w) else
      Writable.work (readNatField z (2+5*w+i.val*(w+1)+1) w))) = _
    apply congrArg (fun b => some (Trial.initial b))
    funext i
    change (if z[2+5*w+i.val*(w+1)]?.getD false then
      Writable.out (readNatField z (2+5*w+i.val*(w+1)+1) w)
      else Writable.work (readNatField z (2+5*w+i.val*(w+1)+1) w)) = a i
    have h1 := (ha i).1
    have h2 := (ha i).2
    change z[2+5*w+i.val*(w+1)]?.getD false = _ at h1
    change readNatField z (2+5*w+i.val*(w+1)+1) w = _ at h2
    rw [h1,h2]
    cases a i <;> rfl
  | closure t m a v =>
    obtain ⟨z,hl,htag,ht,hstate,hi,hw,ho,ha,hv⟩ :=
      decodeParts 1 t m a v (by decide) (Nat.le_of_lt hr.1) hr.2.1 hr.2.2
    refine ⟨z,hl,?_⟩
    unfold decodeTrialBits
    rw [if_neg (not_ne_iff.mpr hl)]
    dsimp only
    rw [htag]
    simp only [hstate,hs,Bind.bind, Option.bind]
    rw [ht,hi,hw,ho,show (⟨m.state,m.inputHead,m.workHead,m.outHead⟩ : Meta Q) = m by cases m; rfl,
      funext ha]
    congr 2
    exact funext hv
  | forbid t m a v =>
    let ext : Fin k ⊕ Bool → Γ := Sum.elim v (fun _ => .blank)
    obtain ⟨z,hl,htag,ht,hstate,hi,hw,ho,ha,hv⟩ :=
      decodeParts 2 t m a ext (by decide) hr.1 hr.2.1 hr.2.2
    refine ⟨z,hl,?_⟩
    unfold decodeTrialBits
    rw [if_neg (not_ne_iff.mpr hl)]
    dsimp only
    rw [htag]
    simp only [hstate,hs,Bind.bind, Option.bind]
    rw [ht,hi,hw,ho,show (⟨m.state,m.inputHead,m.workHead,m.outHead⟩ : Meta Q) = m by cases m; rfl,
      funext ha]
    congr 2
    funext i
    exact hv (.inl i)

theorem boundedRawTrial_rejects_of_state_and_width {k : Nat} (tm : TM 1)
    (c f : Cfg 1 tm.Q) (B d n w : Nat) (A : BoolInv k tm.Q)
    (state : Nat → Option tm.Q) (encodeState : tm.Q → Nat)
    (hs : ∀ q, state (encodeState q) = some q) (hq : ∀ q, encodeState q < 2^w)
    (hb : B+d < 2^w) (hk : 0 < k) (hkB : k ≤ B+d)
    (hm : metaAtMost B (viewMeta c)) (hr : tm.reachesIn n c f) (ht : n ≤ d) (hf : tm.halted f)
    (valid : ∀ z : List Bool, z.length = trialBitLength k w →
      testTrialBits tm c d w state A z = true) : f.output.cells 1 ≠ Γ.one :=
  boundedRawTrial_rejects tm c f B d n w A state hk hkB hm hr ht hf
    (trialCodecCovers_of_state_and_width state encodeState hs hq hb) valid


/- Source: SingleClockFiniteRowEnumeration.lean, lines 789–823
   Original bodies, local namespace. -/
/-- Stock native descriptor state labels, including the sentinel 2^raw.w. -/
def nativeTrialDecodeState (raw : TMDesc) (j : Nat) : Option raw.toTM.Q :=
  if h : j < 2^raw.w+1 then some (⟨j,h⟩ : Fin (2^raw.w+1)) else none

def nativeTrialWidth (raw : TMDesc) (B d : Nat) : Nat :=
  max (raw.w+1) (B+d).size

theorem nativeTrialCodecCovers {k : Nat} (raw : TMDesc) (B d : Nat) :
    TrialCodecCovers (k := k) B d (nativeTrialWidth raw B d) (nativeTrialDecodeState raw) := by
  refine trialCodecCovers_of_state_and_width _ (fun q : raw.toTM.Q => (show Fin (2^raw.w+1) from q).val) ?_ ?_ ?_
  · intro q
    have h : (show Fin (2^raw.w+1) from q).val < 2^raw.w+1 :=
      (show Fin (2^raw.w+1) from q).isLt
    simp only [nativeTrialDecodeState,dif_pos h]
    apply congrArg (fun q : raw.toTM.Q => some q)
    exact Fin.ext rfl
  · intro q
    have h : (show Fin (2^raw.w+1) from q).val < 2^raw.w+1 :=
      (show Fin (2^raw.w+1) from q).isLt
    have hlt : raw.w < nativeTrialWidth raw B d :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    exact (Nat.le_of_lt_succ h).trans_lt (Nat.pow_lt_pow_right (by decide) hlt)
  · exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Actual native descriptor safety at the canonical finite width; no
representation premise, and no hand-picked state dictionary. -/
theorem nativeBoundedRawTrial_rejects {k : Nat} (raw : TMDesc)
    (c f : Cfg 1 raw.toTM.Q) (B d n : Nat) (A : BoolInv k raw.toTM.Q)
    (hk : 0 < k) (hkB : k ≤ B+d) (hm : metaAtMost B (viewMeta c))
    (hr : raw.toTM.reachesIn n c f) (ht : n ≤ d) (hf : raw.toTM.halted f)
    (valid : ∀ z : List Bool, z.length = trialBitLength k (nativeTrialWidth raw B d) →
      testTrialBits raw.toTM c d (nativeTrialWidth raw B d) (nativeTrialDecodeState raw) A z = true) :
    f.output.cells 1 ≠ Γ.one :=
  boundedRawTrial_rejects raw.toTM c f B d n _ A _ hk hkB hm hr ht hf
    (nativeTrialCodecCovers raw B d) valid

end KnotRoundTrip.Next.Coast.Native
