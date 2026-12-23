import ReadCost
import Erase

/-! # Selective hiding without a decision oracle

The retained set is specified by testing supplied certificates, not by
precomputing the answer. Its first coordinate is the next bit taken by the
certificate. Its other coordinates may vary. This is a relation on hidden
continuations, not an assertion that forgetting a raw prefix is an FP map.
-/
namespace WitnessMask
open Complexity PNP LivePairs LiveFork FixedTests Reading Erase Follow
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

/-- The local constraint checks a supplied witness on a proposed child. -/
def allowed (q : Query) : Set Ticket := {u | Ext (child q u.1) u.2}

theorem allowed_iff (q : Query) (i : Bool) :
    (∃ u ∈ allowed q, u.1 = i) ↔ yes (child q i) := by
  constructor
  · rintro ⟨⟨b,w⟩,h,e⟩
    change b = i at e
    subst b
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    exact ⟨(i,w),h,rfl⟩

theorem check_allowed {q : Query} {u : Ticket} (h : u ∈ allowed q) : check q u = u.1 := by
  obtain ⟨i,w⟩ := u
  have old : Ext q w := ⟨h.1,(List.prefix_append q.2 [i]).trans h.2⟩
  cases i
  · simp [check,valid]
  · exact (positive q w).mpr old

/-- Public parity swaps the child names, never selecting a certificate. -/
theorem relation (q : Query) (a b d : Bool) :
    can q a b (allowed q) d ↔ yes (child q ((a ^^ b) ^^ d)) := by
  rw [← allowed_iff]
  have flip (c : Bool) : ((a ^^ b) ^^ c) = d ↔ c = ((a ^^ b) ^^ d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  apply exists_congr
  intro u
  apply and_congr_right
  intro h
  rw [decodes,direction,check_allowed h,flip]

theorem carries {q : Query} {c : Bool} (forced : Forced q c) (a b : Bool) :
    unique q a b (allowed q) ((a ^^ b) ^^ c) := by
  intro d
  rw [relation,forced.2]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem exact_fork (q : Query) (unfinished : ¬ SAT.ThreeSAT.Witness q.1 q.2) (d : Bool) :
    unique q false false (allowed q) d ↔ Forced q d := by
  constructor
  · intro h
    refine ⟨unfinished,fun i => ?_⟩
    have e := (relation q false false i).symm.trans (h i)
    simpa using e
  · intro h
    simpa using carries h false false

/-- If one can read the common bit on every homogeneous nonempty hidden
fiber, one already solves all genuine forced forks. No witness extractor
from the label of one isolated instance is claimed. -/
def CommonReader := ∃ H ∈ P, ∀ q : Query, ¬ SAT.ThreeSAT.Witness q.1 q.2 →
  ∀ d, unique q false false (allowed q) d → (packed q ∈ H ↔ d = true)

theorem no_reader : ArithmeticTransfer.SourceTransfer ↔ ¬ CommonReader := by
  rw [r1_language]
  constructor
  · rintro no ⟨H,hp,rule⟩
    exact no (of_policy H hp (fun q d f => rule q f.1 d ((exact_fork _ f.1 d).mpr f)))
  · intro no hp
    have h := mem_P_preimage (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP [true])) hp
    apply no
    refine ⟨_,h,?_⟩
    intro q nf d only
    have f := (exact_fork q nf d).mp only
    change pair q.1 q.2 ++ [true] ∈ pairLang PrefixLanguage.Live ↔ d = true
    rw [show pair q.1 q.2 ++ [true] = pair q.1 (q.2 ++ [true]) by exact List.append_assoc _ _ _,
      mem_pairLang_pair]
    exact (f.2 true).trans eq_comm

/-- This comparison is global across all inputs. The two tasks have a
common P/FP threshold, even though their individual roles are different. -/
theorem global_equivalence : CommonReader ↔ Matcher := by
  exact not_iff_not.mp (no_reader.symm.trans criterion)
end
end WitnessMask
