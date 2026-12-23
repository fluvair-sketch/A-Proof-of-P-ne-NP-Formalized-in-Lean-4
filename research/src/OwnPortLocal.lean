import OwnPortFillClause
import OwnPortFillRule
import OwnPortFillFP

/-! One polynomial completion procedure for every partial
assignment on every one of the displayed boards. No lane number,
table of intended answers, or collapse hypothesis is given. -/
namespace CoastlineQ.Own.Port.Fill
open Complexity Complexity.SAT
open PNP.Replay
open PNP.PrefixLanguage (Live)
open Needle (Bits)
open scoped Classical
noncomputable section

variable {E : ℕ} (b : Board E) (label : Slot E → Bits) (L : ℕ)

theorem no_site (u : Bits) (k : Slot E) :
    ¬blocked (b.boardFormula label L).encode u (b.site k) := by
  rintro ⟨i,_,_,clause⟩
  have h := (occurs_iff (b.boardSyntax label L) i (b.site k)).mp clause
  obtain ⟨_,a,_,eq,_⟩ := (member b label L _ _ false).mp h
  have high := (List.getElem?_eq_some_iff.mp (b.single k).2.2.1).choose
  omega

theorem extend {u w : Bits} (prefixOf : u <+: w)
    (model : CNF.eval w (b.boardFormula label L)=true) :
    CNF.eval (fill (b.boardFormula label L).encode u) (b.boardFormula label L)=true := by
  let φ := b.boardFormula label L
  have seen := semantics b label L w |>.mp model
  apply (semantics b label L _).mpr
  intro k a
  have bound : b.base.length+L≤φ.encode.length := room b label L
  have first : b.site k<b.base.length := (List.getElem?_eq_some_iff.mp (b.single k).2.2.1).choose
  by_cases yes : Assignment.get (fill φ.encode u) (b.site k)=true
  · exact .inl yes
  have lt : b.site k≤φ.encode.length := by omega
  obtain ⟨inPrefix,value⟩ := origin (no_site b label L u k) lt yes
  have old := (keep prefixOf inPrefix).trans value
  have forcedBit := (seen k a).resolve_left (by rw [old];decide)
  have key : b.base.length+a.val≤φ.encode.length :=
    (Nat.add_le_add_left a.isLt.le _).trans bound
  right
  apply Eq.trans _ forcedBit
  apply follow (occurs_iff (b.boardSyntax label L)) model prefixOf key
  intro negative
  refine ⟨b.site k,inPrefix,value,?_⟩
  apply (occurs_iff (b.boardSyntax label L) _ _).mpr
  exact (member b label L _ _ false).mpr ⟨k,a,rfl,rfl,negative.symm.trans forcedBit⟩

theorem complete_iff (u : Bits) :
    decision (pair (b.boardFormula label L).encode u) ↔ Live (b.boardFormula label L).encode u := by
  let φ := b.boardFormula label L
  rw [decision,complete,pairFst_pair,pairSnd_pair]
  constructor
  · exact fun hit => ⟨_,hit,pref _ _⟩
  rintro ⟨w,⟨⟨ψ,eq,l,model⟩,ok⟩,early⟩
  have same := CNF.encode_injective eq
  subst ψ
  refine ⟨⟨_,rfl,?_,extend b label L early model⟩,ok⟩
  rw [size]
  exact max_le (early.length_le.trans l) le_rfl

def solvesAll (r : PNP.Transfer.Reader) :=
  ∀ {E : ℕ} (b : Board E) (label : Slot E → Bits) (L : ℕ) (u : Bits),
    r.answers (b.boardFormula label L).encode u=true ↔ Live (b.boardFormula label L).encode u

theorem reader_exists : ∃ r : PNP.Transfer.Reader, solvesAll r := by
  let D : Language := {x | decision x}
  have easy : D∈Complexity.P := decision_fp.mem_P
  obtain ⟨k,decode,ok⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep
    PNP.ClockBridge.markedSweep easy
  refine ⟨⟨k,decode⟩,?_⟩
  intro E b label L u
  rw [PNP.Transfer.Reader.answers]
  dsimp only
  rw [ok,decide_eq_true_iff]
  exact complete_iff b label L u

end
end CoastlineQ.Own.Port.Fill
#print axioms CoastlineQ.Own.Port.Fill.extend
#print axioms CoastlineQ.Own.Port.Fill.complete_iff
#print axioms CoastlineQ.Own.Port.Fill.reader_exists
