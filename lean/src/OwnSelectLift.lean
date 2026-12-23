import OwnLabel
import OwnSelectQuery

/-! Extend an interior candidate to all INIT and KEEP rows. The only
additional disjunct reads the exact state field. Clipped counters and
addresses therefore do not restrict the nonterminal agreement. -/
namespace CoastlineQ.Own.Select
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {P : Packet} {I : BoolInv 2 P.D.toTM.Q}

private def totalize (P : Packet) (I : BoolInv 2 P.D.toTM.Q) : BoolInv 2 P.D.toTM.Q :=
  fun t m a v => if m.state = P.D.toTM.qhalt then true else I t m a v

private theorem low_tag {r : Bits} (h : keep r) :
    readNatField r 0 2 = 0 ∨ readNatField r 0 2 = 1 := by
  cases r with
  | nil => exact .inl rfl
  | cons b r =>
    change b = false at h
    subst b
    cases r with
    | nil => exact .inl rfl
    | cons d r =>
      cases d
      · exact .inl rfl
      exact .inr rfl

private theorem all_rows (old : closed P I) (r : Bits) (len : r ∈ rows P) (low : keep r) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state (totalize P I) r = true := by
  unfold testTrialBits
  cases dec : decodeTrialBits (k := 2) P.w P.state r with
  | none => rfl
  | some z =>
    cases z with
    | forbid t m a v =>
      unfold decodeTrialBits at dec
      rw [ite_eq_right (not_not.mpr (show r.length = trialBitLength 2 P.w from len))] at dec
      dsimp only at dec
      rcases low_tag low with h | h
      · rw [h] at dec
        simp at dec
      rw [h] at dec
      cases e : P.state (readNatField r (2+P.w) P.w) <;> simp [e,Option.bind] at dec
    | initial a =>
      by_cases halt : (viewMeta P.cfg).state = P.D.toTM.qhalt
      · simp [testTrial,totalize,halt]
      have interior : Stop.interior P r := by rw [Stop.interior,dec]; exact halt
      have h := old r ⟨len,interior⟩
      rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at h
      simpa only [testTrial,totalize,ite_eq_right halt] using h
    | closure j m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act prior
      by_cases halt : (Staged.after P m v).state = P.D.toTM.qhalt
      · rw [totalize,ite_eq_left halt]
      have interior : Stop.interior P r := by rw [Stop.interior,dec]; exact halt
      have h := old r ⟨len,interior⟩
      rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at h
      rw [totalize,ite_eq_right halt]
      apply (Stop.transition P I _ _ _ _).mp h act
      simpa only [NativeJoin.prior,totalize,ite_eq_right act.2.1] using prior

private theorem halt_gate (code : Stop.Codec P) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧ G.length ≤ 6*P.w+3 ∧
      ∀ t m a v, inv P G t m a v = true ↔ m.state = P.D.toTM.qhalt := by
  let word := Nat.toBits P.w P.D.toTM.qhalt.val
  have shape : Groups.legal (width P.w) (Early.Words.exactWord P.w word) := by
    intro i hi
    have bound := Early.Words.exact_shape hi
    rw [show word.length = P.w from Nat.length_toBits ..] at bound
    unfold width
    omega
  obtain ⟨wf,size,read⟩ := Raw.render _ _ (by unfold width; omega) shape
  refine ⟨_,wf,?_,?_⟩
  · rw [size]
    simpa only [word,Nat.length_toBits] using Early.Words.exact_cost P.w word
  intro t m a v
  change Binary.observe _ (query P.D P.w t m a v) = true ↔ _
  rw [read _ (fixed _ _ _)]
  let tail := Nat.toBits P.w m.inputHead ++ Nat.toBits P.w m.workHead ++ Nat.toBits P.w m.outHead ++
    (keepAddressBits P.w (a 0) ++ keepAddressBits P.w (a 1)) ++
    (initialValueBits (v 0) ++ initialValueBits (v 1))
  have bound (q : P.D.toTM.Q) : q.val < 2^P.w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ q.isLt) (Nat.pow_lt_pow_right (by decide) code.fit)
  refine (Early.Words.field (Nat.toBits P.w t) (Nat.toBits P.w m.state.val) tail
    ?_ (Nat.length_toBits ..).symm ?_).trans ?_
  · simp only [format,typedInvHeader,tail,List.append_assoc]
  · simp only [word,Nat.length_toBits]
  exact ⟨fun e => Fin.ext (faithful (bound _) (bound _) e), fun e => by rw [e]⟩

private theorem bill {m n w g cost : ℕ} (clock : w = 2*n+3)
    (cheap : m*m ≤ 2*cost) (length : g ≤ m+(6*w+3)+1) :
    Coast.Table.price (width w) g ≤ 16384*(cost+(n+1)^2) := by
  let z := 64*(n+1)
  have cap : width w + g + 2 ≤ m+z := by unfold width z; omega
  have paid : Coast.Table.price (width w) g ≤ 2*(m+z)^2 := by
    apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left cap 2))
    unfold Coast.Table.price
    nlinarith
  have split : 2*(m+z)^2 ≤ 4*(m*m)+4*z^2 := by
    rcases le_total m z with h|h
    · obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      nlinarith
    obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le h
    rw [e]
    nlinarith
  have scale : 4*z^2 = 16384*(n+1)^2 := by unfold z; ring
  exact (paid.trans split).trans (by rw [Nat.mul_add]; omega)

variable {j : ℕ} (A : TM j) (pad : ℕ)

theorem lift (C : RawCircuit) (valid : candidate (packet A pad) C) :
    ∃ G : RawCircuit,
      G.encode.length ≤ 16384*(C.encode.length + ((Shore.page A pad).length+1)^2) ∧
      (∀ r : Bits, r.length = Shore.width (Shore.page A pad) → keep r →
        Shore.rawTest (Shore.page A pad) G.encode r = [true]) ∧
      ∀ t m a v, m.state ≠ (machine A).toTM.qhalt →
        inv (packet A pad) G t m a v = inv (packet A pad) C t m a v := by
  let P := packet A pad
  obtain ⟨D,wf,short,same⟩ := reduce (P := P) valid.1
  obtain ⟨H,w,hsize,hread⟩ := halt_gate (codec A pad)
  obtain ⟨G,g,fee,both⟩ := Raw.disjunction wf w
  have semantics : inv P G = totalize P (inv P C) := by
    funext t m a v
    have test := both _ (fixed (raw := P.D) (w := P.w) (t := t) m a v)
    change inv P G t m a v = (inv P D t m a v || inv P H t m a v) at test
    rw [test,same,totalize]
    have flag : inv P H t m a v = true ↔ m.state = P.D.toTM.qhalt := hread t m a v
    by_cases stop : m.state = P.D.toTM.qhalt
    · rw [ite_eq_left stop,flag.mpr stop,Bool.or_true]
    rw [ite_eq_right stop,Bool.eq_false_iff.mpr (mt flag.mp stop),Bool.or_false]
  refine ⟨G,?_,?_,?_⟩
  · have cap : G.length ≤ D.length+(6*P.w+3)+1 :=
      fee.trans (Nat.add_le_add_right (Nat.add_le_add_left hsize _) _)
    exact (RawCircuit.encode_length_le _ _ G rfl g.2).trans
      (bill (Shore.time_level A pad) short cap)
  · intro r len low
    have correct := all_rows valid.2 r (len.trans (Shore.packet_length A pad)) low
    rw [Shore.worker]
    exact congrArg (fun b => [b]) (show testTrialBits P.D.toTM P.cfg P.d P.w P.state
      (inv P G) r = true by rw [semantics]; exact correct)
  intro t m a v active
  change inv P G t m a v = inv P C t m a v
  change m.state ≠ P.D.toTM.qhalt at active
  rw [semantics,totalize,ite_eq_right active]

end
end CoastlineQ.Own.Select
#print axioms CoastlineQ.Own.Select.lift
