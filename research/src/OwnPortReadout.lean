import OwnPortLocal
import OwnPortBit

/-! Actual row recovery from the explicit formula as public data.
Building the formula from the page alone is not assumed. The one
finite-level extension reader works at all depths on every board. -/
namespace CoastlineQ.Own.Port
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next
open PNP.PrefixLanguage (Live)
open PNP.Replay
open Needle (Bits)
open scoped Classical
noncomputable section

variable {E j : ℕ} (b : Board E)

def Fill.output (z u : Bits) (m : ℕ) := ((Fill.fill z u).drop u.length).take m

theorem extract (label : Slot E → Bits) (L : ℕ) (same : ∀ i, (label i).length=L) (i : Slot E) :
    Fill.output (b.boardFormula label L).encode (b.codes i).encode L=label i := by
  let z := (b.boardFormula label L).encode
  let u := (b.codes i).encode
  have live : Live z u := ⟨u++label i,b.boardWitness label L same i,List.prefix_append ..⟩
  have ok := (Fill.complete_iff b label L u).mpr live
  change Fill.decision (pair z u) at ok
  rw [Fill.decision,Fill.complete,pairFst_pair,pairSnd_pair] at ok
  let v := Fill.output z u L
  have l : u.length+L≤z.length := (congrArg (· + L) (b.single i).1).trans_le
    (Fill.room b label L)
  have len : v.length=L := by
    rw [show v=((Fill.fill z u).drop u.length).take L from rfl,List.length_take,
      List.length_drop,Fill.size,min_eq_left (by omega)]
  have ext : u++v <+: Fill.fill z u := by
    obtain ⟨r,h⟩ := Fill.pref z u
    unfold v Fill.output
    rw [←h,List.drop_left,List.prefix_append_right_inj]
    exact List.take_prefix ..
  have p := (b.boardTree label L same i v len.le).mp ⟨_,ok,ext⟩
  rw [List.prefix_iff_eq_take] at p
  exact p.trans (List.take_of_length_le ((same i).trans len.symm).le)

def Fill.lengthAt (p : Bits) := Coast.Native.trialBitLength 2 (2*p.length+3)
def Fill.recover (w : Bits) :=
  Fill.output (pairFst w) (pairSnd (pairSnd w)) (Fill.lengthAt (pairFst (pairSnd w)))

theorem Fill.recover_fp : Fill.recover ∈ FP := by
  have p := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have u := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have w := ((UnaryFn.const 2).mul (UnaryFn.length p)).add (UnaryFn.const 3)
  have m := (((UnaryFn.const 2).add ((UnaryFn.const 5).mul w)).add
    ((UnaryFn.const 2).mul (w.add (UnaryFn.const 1)))).add (UnaryFn.const 8)
  exact take_mem_FP (drop_mem_FP (Fill.fill_fp pairFst_mem_FP u) (UnaryFn.length u)) m

theorem original {A : TM j} {x : Qualified A} (origin : Origin A x b) (i : Slot E) :
    Fill.recover (pair b.formula.encode (pair b.page (b.codes i).encode))=b.row i := by
  have size : Fill.lengthAt b.page=Shore.width b.page := by
    rw [origin.1]
    change Fill.lengthAt (Shore.page A x.val)=Shore.width (Shore.page A x.val)
    rw [Shore.packet_length,Shore.time_level];rfl
  rw [Fill.recover,pairFst_pair,pairSnd_pair,pairSnd_pair,pairFst_pair,size]
  exact extract b b.row _ b.width i

theorem congruent {Q R : Bits → Bits → Bool} {φ : Bits} (e : Q φ=R φ)
    {r h : ℕ} (p : Dialogue Bool r h) :
    Legal Q φ p ↔ Legal R φ p := by
  induction p with
  | stop => exact Iff.rfl
  | read k next ih => exact forall_congr' ih
  | ask f next ih =>
    rw [Legal,Legal,e]
    exact and_congr_right (fun _ => forall_congr' ih)

theorem exact_local {q : PNP.Transfer.Reader} (ok : Fill.solvesAll q) (r h : ℕ) :
    (∃ p : Dialogue Bool r h, b.solves q.answers p) ↔ 2^E≤2^h*(r+1) := by
  let oracle := fun z v => decide (Live z v)
  have truth (z v) : oracle z v=true ↔ Live z v := decide_eq_true_iff
  have eq : q.answers b.commonCNF.encode = oracle b.commonCNF.encode := by
    funext v
    exact Bool.eq_iff_iff.mpr ((ok b b.label b.depth v).trans (truth _ _).symm)
  rw [←b.exact_budget oracle truth r h]
  apply exists_congr
  intro p
  exact and_congr (congruent eq p) Iff.rfl

theorem unconditional :
    ∃ q : PNP.Transfer.Reader, Fill.solvesAll q ∧ ∀ (E : ℕ) (b : Board E) (r h : ℕ),
      (∃ p : Dialogue Bool r h, b.solves q.answers p) ↔ 2^E≤2^h*(r+1) := by
  obtain ⟨q,ok⟩ := Fill.reader_exists
  exact ⟨q,ok,fun _ b => exact_local b ok⟩

end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.Fill.recover_fp
#print axioms CoastlineQ.Own.Port.original
#print axioms CoastlineQ.Own.Port.unconditional
