import VLParitySlice
import SharpCost

/-!
A direct search lower bound, not a cost bound for rechecking the
outputs. An incorrect list member can do anything. On the equal-length
cube, a correct member makes one explicit quartic expression equal to
one. The product of the complements is the single spike.
-/
namespace VerifierLift.Search
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Registers
open VerifierLift.Parity
variable {m k : ℕ} {J : Type}

def out (w : Bits m → Word) (r : Row) (i : Fin m) : Wire (Bits m) :=
  fun v => if get (w v) (x r i) then 1 else 0

/-- Only the 3m register bits of each output need to be computed.
All list members and all of their bits share exactly the same gates. -/
def JointSize (w : J → Bits m → Word) (k : ℕ) :=
  ∃ b ≤ k, ∃ G : List (Wire (Bits m)), Built b G ∧
    ∀ j r i, Free G (out (w j) r i)

def term (w : Bits m → Word) (a : Addr m) : Wire (Bits m) :=
  (fun v => v a) * out w 0 (a 0) * out w 1 (a 1) * out w 2 (a 2)

def score (w : Bits m → Word) : Wire (Bits m) := ∑ a, term w a

theorem zero (w : Bits m → Word) : score w 0 = 0 := by
  simp [score,Finset.sum_apply,term]

theorem single_score (w : Bits m → Word) (v : Bits m) (a : Addr m) :
    term w a v = if occupies (w v) a then v a else 0 := by
  by_cases e : occupies (w v) a
  · simp [term,out,e,e 0,e 1,e 2]
  · rw [ite_eq_right e]
    simp [term,out]
    intro h₂ h₁ h₀
    apply (e _).elim
    intro r
    fin_cases r <;> assumption

theorem success {v : Bits m} (w : Bits m → Word)
    (ok : ThreeSAT.Witness (encoded v) (w v)) : score w v = 1 := by
  obtain ⟨⟨φ,eq,_,sat⟩,_⟩ := ok
  have e : form v = φ := CNF.encode_injective eq
  subst φ
  obtain ⟨baseValid,signal⟩ := (form_iff _ _).mp sat
  obtain ⟨a,ha⟩ := exists_address baseValid
  have yes := signal a ha
  have bit : v a = 1 := ((by decide : ∀ b : F, b=0 ∨ b=1) _).resolve_left yes
  rw [score,Finset.sum_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [single_score,ite_eq_left ha,bit]
  · intro b _ ne
    rw [single_score,ite_eq_right (show ¬ occupies (w v) b from
      fun hb => ne (Registers.single baseValid hb ha))]

theorem score_low {R : List (Parity.Test (Bits m))} (w : Bits m → Word)
    (flat : ∀ r i, Flat R (out w r i)) : Low R 4 (score w) := by
  apply Low.sum
  intro a
  have p : Low R 1 (fun v : Bits m => v a) :=
    Low.linear (S:=R) (LinearMap.proj a : Parity.Test (Bits m))
  exact ((p.mul (flat _ _).low).mul (flat _ _).low).mul (flat _ _).low

variable [Fintype J]

theorem lower {w : J → Bits m → Word} (gates : JointSize w k)
    (covers : ∀ v : Bits m, v ≠ 0 → ∃ j, ThreeSAT.Witness (encoded v) (w j v)) :
    m^3 ≤ k + 4*Fintype.card J := by
  obtain ⟨b,le,G,built,outputs⟩ := gates
  obtain ⟨R,len,flat⟩ := built.restrict
  let miss := fun j => (1 : Wire (Bits m)) + score (w j)
  have low (j : J) : Low R 4 (miss j) :=
    Low.plus (Low.const 1) (score_low (w j) fun r i => (outputs j r i).flat flat)
  have spike := Low.prod low Finset.univ
  have center : (∏ j, miss j) 0 = 1 := by
    simp [Finset.prod_apply,miss,zero]
  have outside (v : Bits m) (ne : v ≠ 0) : (∏ j, miss j) v = 0 := by
    obtain ⟨j,hj⟩ := covers v ne
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [show miss j v = 1 + score (w j) v from rfl,success _ hj]
    decide
  have h := spike.spike center outside
  rw [addr_count,len,Finset.card_univ,mul_comm _ 4] at h
  omega

theorem miss_all {w : J → Bits m → Word} (gates : JointSize w k)
    (small : k + 4*Fintype.card J < m^3) :
    ∃ v : Bits m, v ≠ 0 ∧ encoded v ∈ ThreeSAT.language ∧
      ∀ j, ¬ThreeSAT.Witness (encoded v) (w j v) := by
  have fail := mt (lower gates) (Nat.not_le_of_lt small)
  push Not at fail
  obtain ⟨v,nonzero,bad⟩ := fail
  have some : ∃ a, v a ≠ 0 := by by_contra! no;exact nonzero (funext no)
  obtain ⟨a,ha⟩ := some
  have sat : CNF.eval (exampleWord a) (form v) = true := by
    apply (form_iff _ _).mpr
    exact ⟨(works a).1,fun b hb => (Registers.single (works a).1 (works a).2 hb) ▸ ha⟩
  have ok : ThreeSAT.Witness (encoded v) (exampleWord a) :=
    ⟨⟨form v,rfl,(fits v a).trans (Nat.le_succ _),sat⟩,
     (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (form_ok v)⟩
  exact ⟨v,nonzero,(ThreeSAT.mem_language_iff_witness _).mpr ⟨_,ok⟩,bad⟩

end
end VerifierLift.Search
