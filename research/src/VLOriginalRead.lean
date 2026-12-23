import VLAlignedEndpoint
import VLPairThreshold

/-!
Tie the optimized residue statistic to the actual project reader for
every single formula-prefix pair, not just the root bit. No Supply
is assumed in the two-way decoder test. Supplying a legal source
parameter then gives both of the original bills for the same reader.
-/
namespace VerifierLift.Aligned
noncomputable section
open scoped Classical
open Complexity Complexity.SAT PNP Replay
open Source (Word)
open VerifierLift.Lattice (Cube)
variable {t : ℕ}

def prefixTest (x p : Word) (z : Cube (x.length+1)) :=
  ThreeSAT.Witness x (List.ofFn z) ∧ p <+: List.ofFn z

theorem exists_prefix (x p : Word) :
    (∃ z, prefixTest x p z) ↔ PrefixLanguage.Live x p := by
  constructor
  · exact fun ⟨z,h⟩ => ⟨_,h⟩
  rintro ⟨w,⟨⟨φ,e,le,ok⟩,legal⟩,pre⟩
  let v := w ++ List.replicate (x.length+1-w.length) false
  have size : v.length=x.length+1 := by
    simp only [v,List.length_append,List.length_replicate]
    omega
  obtain ⟨z,eq⟩ := Area.recode v size
  refine ⟨z,?_⟩
  rw [prefixTest,eq]
  exact ⟨⟨⟨φ,e,size.le,(CNF.eval_append_replicate_false _ _ _).trans ok⟩,legal⟩,
    pre.trans (List.prefix_append _ _)⟩

def score (t : ℕ) (x p : Word) :=
  Nat.card (Residue.shared (bits t (x.length+1))
    (Residue.fixed (history t (prefixTest x p))))

def drops (t : ℕ) (x p : Word) :=
  score t x p < 2^(bits t (x.length+1)*N t (x.length+1))

theorem measured (t : ℕ) (x p : Word) :
    score t x p =
      2^(bits t (x.length+1)*(N t (x.length+1)-
        if PrefixLanguage.Live x p then gain t (x.length+1) else 0)) := by
  have h := (canonical t (prefixTest x p) (precision t _).2.2).2.2
  simp only [excess,exists_prefix] at h
  exact h

theorem drop_iff (t : ℕ) (x p : Word) : drops t x p ↔ PrefixLanguage.Live x p := by
  rw [drops,measured]
  by_cases h : PrefixLanguage.Live x p
  · rw [ite_eq_left h]
    have plus : 0<gain t (x.length+1) := by
      have z : 0<k t (x.length+1) := (radix _ _).2.1
      exact pow_pos z _
    have big : 0<N t (x.length+1) := by unfold N;positivity
    have qpos : 0<bits t (x.length+1) :=
      lt_of_lt_of_le (Nat.succ_pos _) (precision _ _).2.2
    exact iff_of_true (Nat.pow_lt_pow_right (by decide)
      (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt big plus) qpos)) h
  · simp [h]

def Decoder (t : ℕ) (r : Transfer.Reader) :=
  ∀ x p, r.answers x p=true ↔ drops t x p

theorem decode_iff (t : ℕ) (r : Transfer.Reader) :
    Decoder t r ↔ Transfer.Correct r := by
  simp only [Decoder,Transfer.Correct,drop_iff]

theorem interface (t : ℕ) :
    (Nonempty Weaving.Supply ↔ ∃ r : Transfer.Reader, Decoder t r) ∧
    (ArithmeticTransfer.SourceTransfer ↔ ∀ r : Transfer.Reader, ¬Decoder t r) := by
  have eq : Nonempty Weaving.Supply ↔ ∃ r : Transfer.Reader, Decoder t r := by
    simp only [decode_iff]
    exact Weaving.supply_iff_reader
  exact ⟨eq,by rw [ArithmeticTransfer.source_iff_no_supply,eq,not_exists]⟩

theorem actual (s : Weaving.Supply) (t : ℕ) (x p : Word) :
    let a := x.length+1
    let q := bits t a
    let v := prefixTest x p
    let u := BarrierRoundTrip.LapPrice.joint s (Residue.fixed (history t v))
    u.precise q ∧ u.charge q=q*N t a ∧
    Nat.card (Residue.shared q u.toBook) =
      2^(q*(N t a-if s.reader.answers x p=true then gain t a else 0)) ∧
    (∀ z : ArithmeticTransfer.Joint s (scale t a), z.run=u.run → z.precise q →
      u.charge q≤z.charge q ∧ (z.charge q=u.charge q →
        Nat.card (Residue.shared q z.toBook) ≤ Nat.card (Residue.shared q u.toBook))) := by
  have h := joined s t (prefixTest x p)
  obtain ⟨_,_,_,ok,_,_,c,_,best,_⟩ := h
  have v := measured t x p
  simp only [← s.correct x p] at v
  exact ⟨ok,c,v,best⟩

end
end VerifierLift.Aligned
