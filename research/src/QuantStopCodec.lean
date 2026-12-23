import QuantRows
import CoastSound

/-! Terminal queries can outgrow a field at the next tick. Encode a
FORBID row for their exact low bits. Addresses stay fixed, and the
projected time does not exceed the original deadline. -/
namespace CoastlineQ.Quant.Stop
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native

structure Codec (P : Packet) : Prop where
  fit : P.D.w < P.w
  round : ∀ s : P.D.toTM.Q, P.state s.val = some s

private theorem rawBound (r : Bits) (w : ℕ) (i : Fin 2) :
    addressAtMost (2^w-1) (initialAddr w r i) := by
  have small (j : ℕ) : readNatField r j w < 2^w := by
    unfold readNatField
    exact (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  unfold initialAddr
  dsimp only
  split <;> exact Nat.le_sub_one_of_lt (small _)

variable {P : Packet} {r : Bits} {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr}

theorem initialBound (h : decodeTrialBits (k:=2) P.w P.state r = some (.initial a)) :
    ∀ i, addressAtMost (2^P.w-1) (a i) := by
  rw [decoded_initial_addr _ _ _ h]
  exact rawBound r P.w

theorem closureBound {v : Fin 2 ⊕ Bool → Γ}
    (h : decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v)) :
    ∀ i, addressAtMost (2^P.w-1) (a i) := by
  rw [(closure_decoded_original_fields _ _ _ _ _ _ h).2.2.2.2.2.1]
  exact rawBound r P.w

theorem forbidBound {v : Ink}
    (h : decodeTrialBits (k:=2) P.w P.state r = some (.forbid t m a v)) :
    ∀ i, addressAtMost (2^P.w-1) (a i) := by
  rw [(forbid_fields _ _ _ _ _ _ h).2.2.2.2]
  exact rawBound r P.w

def clip (w n : ℕ) := Nat.fromBits (Nat.toBits w n)
def project {Q : Type} (w : ℕ) (m : Meta Q) : Meta Q :=
  ⟨m.state,clip w m.inputHead,clip w m.workHead,clip w m.outHead⟩

theorem clipBits (w n : ℕ) : Nat.toBits w (clip w n) = Nat.toBits w n := by
  simpa only [Nat.length_toBits,clip] using Nat.toBits_fromBits (Nat.toBits w n)

theorem clipBound (w n : ℕ) : clip w n ≤ 2^w-1 := by
  rw [clip,Nat.fromBits_toBits_mod]
  exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem clipLe (w n : ℕ) : clip w n ≤ n := by
  rw [clip,Nat.fromBits_toBits_mod]
  exact Nat.mod_le _ _

theorem sameQuery (D : TMDesc) (w t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    query D w (clip w t) (project w m) a v = query D w t m a v := by
  simp only [query,typedInvHeader,project,clipBits]

/-- No upper bound on the original time or the three original heads. -/
theorem spelling (codec : Codec P) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink)
    (bounded : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    ∃ r ∈ rows P, decodeTrialBits (k:=2) P.w P.state r =
      some (.forbid (clip P.w t) (project P.w m) a v) := by
  let j := clip P.w t
  let B := 2^P.w-1-j
  have cap : B+j = 2^P.w-1 := Nat.sub_add_cancel (clipBound P.w t)
  have small (q : P.D.toTM.Q) : q.val < 2^P.w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ q.isLt) (Nat.pow_lt_pow_right (by decide) codec.fit)
  have cover : TrialCodecCovers (k:=2) B j P.w P.state := by
    apply trialCodecCovers_of_state_and_width P.state (fun q => q.val) codec.round small
    rw [cap]
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  apply cover (.forbid j (project P.w m) a v)
  change j ≤ j ∧ metaAtMost (B+j) (project P.w m) ∧ ∀ i, addressAtMost (B+j) (a i)
  rw [cap]
  exact ⟨le_rfl,⟨clipBound _ _,clipBound _ _,clipBound _ _⟩,bounded⟩

theorem terminal (codec : Codec P) (F : Bits → Bool)
    (pass : ∀ r∈rows P, check P.D P.w P.d P.cfg P.state F r=true)
    {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Ink}
    (lt : t≤P.d) (halt : m.state=P.D.toTM.qhalt) (valid : distinctB a=true)
    (bounded : ∀ i, addressAtMost (2^P.w-1) (a i))
    (seen : applyAt P.D P.w F t m a v=true) : dangerB a v=false := by
  obtain ⟨r,len,dec⟩ := spelling codec t m a v bounded
  have ok := pass r len
  apply Bool.eq_false_iff.mpr
  intro danger
  have active : clip P.w t ≤ P.d ∧ (project P.w m).state = P.D.toTM.qhalt ∧
      distinctB a = true ∧ dangerB a v = true := ⟨(clipLe _ _).trans lt,halt,valid,danger⟩
  rw [check,testTrialBits_valid _ _ _ _ _ _ _ _ dec] at ok
  simp only [testTrial,ite_eq_left active] at ok
  change (!F (query P.D P.w (clip P.w t) (project P.w m) a v)) = true at ok
  change F (query P.D P.w t m a v) = true at seen
  rw [sameQuery,seen] at ok
  contradiction

end CoastlineQ.Quant.Stop
#print axioms CoastlineQ.Quant.Stop.initialBound
#print axioms CoastlineQ.Quant.Stop.closureBound
#print axioms CoastlineQ.Quant.Stop.forbidBound
#print axioms CoastlineQ.Quant.Stop.spelling
#print axioms CoastlineQ.Quant.Stop.terminal
