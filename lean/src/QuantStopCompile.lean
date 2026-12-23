import QuantStopSemantic
import QuantStopPrint
import QuantBinary

/-! Compile the exact terminal policy on the original fields.
The proof checks every decoded trial. No hypothesis that subsequent
time or head coordinates still fit is used. -/
namespace CoastlineQ.Quant.Stop
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native
open scoped Classical
noncomputable section
variable {P : Packet} {G : BoolFormula} {A B : BoolInv 2 P.D.toTM.Q}

def circuit (P : Packet) (G : BoolFormula) :=
  (StopPrint.finish P.D P.w G).compileRaw (width P.w)

def agree (P : Packet) (A B : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m (a : Addr) (v : Ink), (∀ i, addressAtMost (2^P.w-1) (a i)) →
    A t m a v=B t m a v

theorem test_eq (same : agree P A B) (r : Bits) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state A r=true ↔
    testTrialBits P.D.toTM P.cfg P.d P.w P.state B r=true := by
  unfold testTrialBits
  cases e : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    cases z with
    | initial a =>
      have eq := same 0 (viewMeta P.cfg) a (fun i => viewCell P.cfg (a i)) (initialBound e)
      simp only [testTrial,eq]
    | forbid t m a v =>
      have eq := same t m a v (forbidBound e)
      simp only [testTrial,eq]
    | closure t m a v =>
      have bd := closureBound e
      have inside (o : ℕ) : readNatField r o P.w < 2^P.w := by
        unfold readNatField
        exact (Nat.fromBits_lt_pow_length _).trans_le
          (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      obtain ⟨_,_,_,u,w,_⟩ := closure_decoded_original_fields _ _ _ _ _ _ e
      have all (i : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a i) := by
        cases i with
        | inl i => exact bd i
        | inr j =>
          cases j
          · change m.workHead ≤ _
            rw [u];exact Nat.le_sub_one_of_lt (inside _)
          · change m.outHead ≤ _
            rw [w];exact Nat.le_sub_one_of_lt (inside _)
      have pre : NativeJoin.prior A t m a v=NativeJoin.prior B t m a v := by
        rw [NativeJoin.prior,NativeJoin.prior]
        apply congrArg testAllKeep
        funext f
        dsimp only
        rw [same _ _ _ _ (fun i => all (f i))]
      rw [transition,transition,pre,same _ _ _ _ bd]

theorem compile (codec : Codec P) (vars : Groups.legal (width P.w) G) :
    (circuit P G).WellFormed (width P.w) ∧
    (circuit P G).encode.length≤Table.price (width P.w) (G.size+32*(P.w+1)) ∧
    agree P (invariantOfCode (k:=2) P.D P.w (circuit P G))
      (wired P id (Groups.labels (width P.w) G)) := by
  let F := StopPrint.finish P.D P.w G
  have ok (x : Bits) : Table.fits (width P.w) {x} (fun y => F.eval (Table.atBit y)) F :=
    ⟨StopPrint.shape vars,fun _ _ => rfl⟩
  have pos : 0<width P.w := by unfold width;omega
  obtain ⟨wf,price,_⟩ := Table.compiled pos _ (ok [])
  refine ⟨wf,price.trans (Table.mono (StopPrint.cost _ _ _)),?_⟩
  intro t m a v bounded
  let x := query P.D P.w t m a v
  have w : x.length=width P.w := fixed m a v
  have e : (circuit P G).eval? x=some (F.eval (Table.atBit x)) :=
    (Table.compiled pos _ (ok x)).2.2 x (Finset.mem_singleton_self _) w
  have h : value id (Groups.labels (width P.w) G) x=G.eval (Table.atBit x) := by
    apply Bool.eq_iff_iff.mpr
    rw [value_iff,id_eq,Groups.mem,and_iff_right w]
  change ((circuit P G).eval? x).getD false=
    (if m.state=P.D.toTM.qhalt then !(dangerB a v) else value id (Groups.labels (width P.w) G) x)
  rw [e,h]
  exact StopPrint.eval P.D codec.fit G t m a v bounded

theorem issue (codec : Codec P) (vars : Groups.legal (width P.w) G)
    (holds : valid P id (Groups.labels (width P.w) G)) {n : ℕ}
    (budget : Table.price (width P.w) (G.size+32*(P.w+1))≤n^3) :
    Binary.works P n := by
  obtain ⟨wf,fee,eq⟩ := compile codec vars
  exact ⟨_,⟨wf,fee.trans budget⟩,fun r l => (test_eq eq _).mpr (holds r l)⟩

end
end CoastlineQ.Quant.Stop
#print axioms CoastlineQ.Quant.Stop.test_eq
#print axioms CoastlineQ.Quant.Stop.compile
#print axioms CoastlineQ.Quant.Stop.issue
