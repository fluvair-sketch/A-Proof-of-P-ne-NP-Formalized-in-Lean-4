import CubeNeedlePrice
import CubeProbeExact

/-! The observed truth table has exactly the old worker's width and
contains all its rows. Distinct holes are different semantic tests,
not duplicated spellings. -/
namespace KnotRoundTrip.Next.Saturation.Wide
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own Coast.Native Feedback.Native
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {w j pad : ℕ} {p c x y : W} {M : TM j} {C : RawCircuit} {q : Polynomial ℕ}

abbrev Index (w : ℕ) := Fin (2^w) × Fin (2^w)
def target (i : Index w) := Head.addresses i.1.val i.2.val
def row (i : Index w) := Head.frameWord w i.1.val i.2.val

theorem count (w : ℕ) : Fintype.card (Index w)=2^(w+w) := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_add]

theorem separate : Function.Injective (target (w:=w)) := by
  intro i k h
  exact Prod.ext (Fin.ext (Writable.work.inj (congrFun h 0)))
    (Fin.ext (Writable.out.inj (congrFun h 1)))

theorem legal (i : Index w) :
    distinctB (target i)=true ∧ ∀ a, addressAtMost (2^w-1) (target i a) := by
  constructor
  · apply (distinctB_correct _).mpr
    intro x y eq
    fin_cases x <;> fin_cases y <;> first | rfl | contradiction
  intro a
  fin_cases a
  · exact Nat.le_sub_one_of_lt i.1.isLt
  exact Nat.le_sub_one_of_lt i.2.isLt

theorem encoded (P : CoastlineQ.Quant.Packet) (i : Index P.w) :
    names P (target i) (row i) := Head.decode P.state i.1.isLt i.2.isLt

theorem unique {P : CoastlineQ.Quant.Packet} {r : W} {i k : Index P.w}
    (a : names P (target i) r) (b : names P (target k) r) : i=k :=
  separate (Trial.initial.inj (Option.some.inj (a.symm.trans b)))

def view (p c : W) : OnlineExtension.Table (Fin (Shore.width p)) :=
  fun v => decide (demand p c (word v))

theorem universal_table {X : Type} (t : X → Bool) :
    Read.all t=true ↔ ∀ i, t i=true := by
  unfold Read.all
  exact decide_eq_true_iff

theorem all_iff (v : p∈Shore.dom) (h : Drop.Contract q) (c : W) :
    Read.all (view p c)=true ↔ Drop.output (Drop.folded q p c)=1 := by
  refine (universal_table (view p c)).trans (Iff.trans ?_ (Drop.ordinary h p c).symm)
  constructor
  · intro a
    refine ⟨v,fun r size => ?_⟩
    have u := a (Feedback.Native.take (Shore.width p) r)
    have k : demand p c (word (Feedback.Native.take (Shore.width p) r)) := of_decide_eq_true u
    rwa [raw size] at k
  exact fun g x => decide_eq_true (g.2 _ (nbits x))

def surface (M : TM j) (pad : ℕ) (D : Index (Shore.span M pad) → RawCircuit) :=
  fun i => view (Shore.page M pad) (D i).encode

structure Family (M : TM j) (pad : ℕ) (C : RawCircuit)
    (D : Index (Shore.span M pad) → RawCircuit) : Prop where
  base : Bare.original M pad C
  all : view (Shore.page M pad) C.encode=fun _ => true
  codes : ∀ i, Bare.original M pad (D i)
  rows : ∀ i r, ¬demand (Shore.page M pad) (D i).encode r ↔
    names (Select.packet M pad) (target i) r
  removeOne : ∀ i, remove (Select.packet M pad) (target i) C (D i)

variable {D : Index (Shore.span M pad) → RawCircuit}

theorem manufacture (src : Source (Select.packet M pad) (Shore.page M pad).length C) :
    ∃ D, Family M pad C D := by
  let P := Select.packet M pad
  choose D wf fee edit all using fun i : Index P.w =>
    src.varied (target i) (legal i).1 (legal i).2
  refine ⟨D,⟨src.normal,src.length⟩,?_,fun i => ⟨wf i,fee i⟩,?_,edit⟩
  · funext v
    exact decide_eq_true ((Head.test_iff M pad _ _).mpr (src.law _))
  intro i r
  exact (not_congr (Head.test_iff M pad _ _)).trans (all _ _)

theorem disjoint (g : Family M pad C D) : Read.DisjointFailures (surface M pad D) := by
  constructor
  · intro i
    have len : (row i).length=Shore.width (Shore.page M pad) :=
      (Head.frame_size _ _ _).trans (Shore.packet_length M pad).symm
    refine ⟨Feedback.Native.take _ (row i),?_⟩
    rw [surface,view,raw len]
    exact decide_eq_false ((g.rows _ _).mpr (encoded _ _))
  intro i k x a b
  rw [surface,view,decide_eq_false_iff_not] at a b
  exact unique ((g.rows _ _).mp a) ((g.rows _ _).mp b)

theorem distinct_meaning (g : Family M pad C D) {i k : Index (Shore.span M pad)}
    (h : Semantic.same (Shore.page M pad) (row i) (row k)) : i=k := by
  have e := (g.rows i (row i)).mpr (encoded _ _)
  have miss := mt (h _ (g.codes i).2).mpr e
  exact unique ((g.rows i (row k)).mp miss) (encoded _ _)

end
end KnotRoundTrip.Next.Saturation.Wide
