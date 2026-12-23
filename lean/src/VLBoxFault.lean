import VLSharedRows
import VLBoxRead

/-! Use the two addresses as the corner being verified. The generator
never tests whether the whole proposed output row is correct. It reads
the proposed endpoint once and compares two individual entries. -/
namespace VerifierLift.Fault
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open Shores (span)
open Loop (H Prow)
open Known (debt eligible)
open VerifierLift.Lattice (Cube)
variable {f : Word → Word} {y a w : Word}

def mismatch (f : Word → Word) (y a w : Word) :=
  eligible y a ∧ ¬(H y a w ↔ Prow y (f (pair y a)) w)

def check (f : Word → Word) (y z : Word) :=
  mismatch f y (z.take (span y)) (z.drop (span y))

def arity (y : Word) := span y+span y
def predicate (f : Word → Word) (y : Word) : Cube (arity y) → Prop :=
  fun z => check f y (List.ofFn z)

theorem mismatch_fp (hf : f ∈ FP) {u v t : Word → Word}
    (hu : u ∈ FP) (hv : v ∈ FP) (ht : t ∈ FP) :
    FPPred (fun z => mismatch f (u z) (v z) (t z)) := by
  obtain ⟨e,h⟩ := Loop.local_bits hf hu hv ht
  apply (Known.use_fp hu hv).and
  apply ((h.and e.not).or (h.not.and e)).of_iff
  intro z
  tauto

theorem check_fp (hf : f ∈ FP) {u v : Word → Word} (hu : u ∈ FP) (hv : v ∈ FP) :
    FPPred (fun z => check f (u z) (v z)) :=
  mismatch_fp hf hu (take_mem_FP hv (Shores.span_fp.comp hu))
    (drop_mem_FP hv (Shores.span_fp.comp hu))

theorem words (f : Word → Word) (y : Word) :
    (∃ z, predicate f y z) ↔
      ∃ a w : Word, a.length=span y ∧ w.length=span y ∧ mismatch f y a w := by
  constructor
  · rintro ⟨z,hit⟩
    refine ⟨(List.ofFn z).take (span y),(List.ofFn z).drop (span y),?_,?_,hit⟩
    · rw [List.length_take,List.length_ofFn,arity];omega
    · rw [List.length_drop,List.length_ofFn,arity];omega
  · rintro ⟨a,w,ha,hw,bad⟩
    obtain ⟨z,hz⟩ := Area.recode (a++w) (n:=arity y) (by rw [List.length_append,ha,hw,arity])
    refine ⟨z,?_⟩
    rw [predicate,check,hz,← ha,List.take_left,List.drop_left]
    exact bad

theorem read_nonzero (ha : a.length=span y) (hw : w.length=span y) :
    Known.restricted f y (Loop.name y a) (Loop.name y w)≠0 ↔ mismatch f y a w := by
  by_cases allowed : eligible y a
  · rw [Known.selected _ allowed _ hw,mismatch,and_iff_right allowed]
    by_cases h : H y a w <;> by_cases e : Prow y (f (pair y a)) w <;>
      norm_num [Loop.indicator,h,e]
  · have no : ¬ Known.keep y (Loop.name y a) := by rw [Known.keep,Loop.undo ha];exact allowed
    simp [Known.restricted,no,mismatch,allowed]

theorem nonzero (f : Word → Word) (y : Word) :
    (∃ z, predicate f y z) ↔ debt f y≠0 := by
  rw [words,Known.debt,Ne,DefectBill.zero_rank]
  constructor
  · rintro ⟨a,w,ha,hw,bad⟩ eq
    exact (read_nonzero ha hw).mpr bad (by rw [eq];rfl)
  · intro nz
    by_contra no
    apply nz
    ext i j
    rw [Matrix.zero_apply]
    by_cases h : Loop.inside y i ∧ Loop.inside y j
    · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := h
      exact Classical.byContradiction fun bad =>
        no ⟨a,w,ha,hw,(read_nonzero ha hw).mp bad⟩
    · simp [Known.restricted,Loop.errors,Loop.square,h]

theorem at_infinity (sep : P≠NP) (hf : f ∈ FP) (N : ℕ) :
    ∃ y ∈ Anchor.visible, N ≤ y.length ∧ ∃ z, predicate f y z := by
  obtain ⟨x,_,_,big,ok,high,_⟩ := Known.large sep f hf 0 N
  let y := Known.expand x
  have wide := high _ (Known.values f y).2.1.1
  rw [Polynomial.eval_zero] at wide
  change Loop.baseCost y+0 < Loop.baseCost y+debt f y at wide
  exact ⟨y,ok,big,(nonzero f y).mpr (by omega)⟩

theorem unlimited (h : Known.Shared f) (x : Word) (m : ℕ) :
    ∃ z, predicate f (Anchor.board (m+2) x) z :=
  (nonzero _ _).mpr (Nat.ne_of_gt ((by positivity : 0 < (2:ℕ)^m).trans_le
    (Known.all_shared h x m)))

end
end VerifierLift.Fault
