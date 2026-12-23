import OwnCubePressKernel

/-! Two tests remain accessible on the full public board.
For a fixed cell, the released reply alone is insufficient on
the positive branch. For the entire row, the exact retained
information is the original index width. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

variable {p : Bits} {n E : ℕ} (s : Supply) (P : Pairs p n)
    (z : Bits) (f : Slot E → Input n)

def pairRead (s : Supply) (d : Bool) (u : Bits) :=
  [observe s d false (pairFst u) (pairSnd u),observe s d true (pairFst u) (pairSnd u)]

theorem transmitted (d : Bool) : pairRead s d ∈ FP := by
  have one (lock : Bool) :
      (fun u => [observe s d lock (pairFst u) (pairSnd u)])∈FP := by
    apply mem_FP_of_eq ((poly s d lock).ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false]))
    intro u
    cases h : observe s d lock (pairFst u) (pairSnd u) <;> rfl
  exact Cobham.appendFn_mem_FP (one false) (one true)

theorem reads_both (x y : Input n) (d : Bool) :
    pairRead s d (pair (middle P z) (queryWord P x y)) =
      [decide (x=y ∨ z∈SAT.language),decide (x=y)] := by
  have a := Bool.eq_iff_iff.mpr ((free_bit s P z x y d).trans decide_eq_true_iff.symm)
  have c := Bool.eq_iff_iff.mpr ((locked_bit s P z x y d).trans decide_eq_true_iff.symm)
  simp only [pairRead,pairFst_pair,pairSnd_pair,a,c]

def rows (d lock : Bool) (i j : Slot E) :=
  observe s d lock (middle P z) (queryWord P (f i) (f j))

theorem equal_free (sat : z∈SAT.language) (d : Bool) (i j : Slot E) :
    rows s P z f d false i j=true := (free_bit s P z _ _ d).mpr (.inr sat)

theorem position (inj : Function.Injective f) (d : Bool) (i j : Slot E) :
    rows s P z f d true i j=true ↔ i=j :=
  (locked_bit s P z _ _ d).trans inj.eq_iff

def Restores {Y : Type} (d : Bool) (extra : Slot E → Y) :=
  ∃ answer : (Slot E → Bool) → Y → Slot E → Bool,
    ∀ i j, answer (rows s P z f d false i) (extra i) j=rows s P z f d true i j

theorem memory_iff (sat : z∈SAT.language) (inj : Function.Injective f)
    (d : Bool) {Y : Type} (extra : Slot E → Y) :
    Restores s P z f d extra ↔ Function.Injective extra := by
  constructor
  · rintro ⟨a,ok⟩ i j e
    have same : rows s P z f d false i=rows s P z f d false j :=
      funext fun _ => (equal_free s P z f sat d _ _).trans (equal_free s P z f sat d _ _).symm
    have now := ok i i
    rw [same,e,ok,(position s P z f inj d i i).mpr rfl] at now
    exact ((position s P z f inj d j i).mp now).symm
  intro one
  exact ⟨fun _ => Function.extend extra (rows s P z f d true) (fun _ _ => false),
    fun i j => by simp only [one.extend_apply]⟩

theorem exact_bits (sat : z∈SAT.language) (inj : Function.Injective f)
    (d : Bool) (k : ℕ) :
    (∃ extra : Slot E → Fin k → Bool, Restores s P z f d extra) ↔ E≤k := by
  have eq : Fintype.card (Slot E)≤Fintype.card (Fin k → Bool) ↔ E≤k := by
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_iff_right (by decide : 1<2)
  rw [←eq]
  constructor
  · rintro ⟨f',yes⟩
    exact Fintype.card_le_of_injective _ ((memory_iff s P z f sat inj d f').mp yes)
  intro ok
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le ok
  exact ⟨a,(memory_iff s P z f sat inj d a).mpr a.injective⟩

theorem no_summary (sat : z∈SAT.language) (inj : Function.Injective f)
    (d : Bool) (many : 0<E) : ¬Restores s P z f d (fun _ => ()) := by
  intro law
  have one := (memory_iff s P z f sat inj d _).mp law
  have bound := Fintype.card_le_of_injective _ one
  rw [Fintype.card_fin,Fintype.card_unit] at bound
  exact (Nat.one_lt_two_pow many.ne').not_ge bound

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.transmitted
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.reads_both
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.exact_bits
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.no_summary
