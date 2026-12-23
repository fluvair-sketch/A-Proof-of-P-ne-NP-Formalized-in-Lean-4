import ReturnSearch
import KernelNormal

/-! The two readings use the very same board and the very same Cauchy
mask. The resource level is the part that need not be preserved. -/
namespace BarrierRoundTrip.Observations
open Complexity
open LivePairs (Query yes view)
open FixedTests (packed)
open SecondExchange
open Weave.OddCube (Corner Filling)
open PNP.TriangleSimulation (signature signature_refines)
open scoped Classical
noncomputable section

abbrev Row := SecondExchange.Board 7

private theorem read_slot (j : Slot 7) :
    ∃ f ∈ FP, ∀ x (a : Row), f (wire x a) = a j := by
  cases j with
  | none =>
    exact ⟨_,mem_FP_comp pairSnd_mem_FP pairFst_mem_FP, fun x a => by
      simp only [Function.comp_apply,wire,pairSnd_pair,pairFst_pair]⟩
  | some i =>
    obtain ⟨f,h,read⟩ := read_code_fp i
    exact ⟨_,mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) h,fun x a => by
      simp only [Function.comp_apply,wire,pairSnd_pair,read]⟩

def liveRow (q : Query) (a : Row) : Filling :=
  fun j => decide (yes (q.1,a (e j)))

/-- One fixed report level works on every input when P = NP. -/
theorem uniform_read (equal : P = NP) :
    ∃ (h : ℕ) (d : List ℕ → Filling), ∀ (q : Query) (a : Row),
      d (obs h (packed q) a) = liveRow q a := by
  obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse equal
  choose get fp read using fun j : Corner => read_slot (e j)
  let source := fun z => pairFst (pairFst z)
  have h : source ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  let test := fun (j : Corner) (z : List Bool) => s.reader.answers (source z) (get j z) = true
  have computable (j : Corner) : {z | test j z} ∈ P :=
    FPPred.mem_P ((FixedTests.read s.reader.level (fun t => s.reader.decode t = true)).comp
      (mem_FP_pair h (fp j)))
  choose k cap using fun j => (FixedTests.test_iff _).mp (computable j)
  let H := Finset.univ.sup k
  have top (j : Corner) := (cap j).mono (show k j ≤ H from Finset.le_sup (f:=k) (Finset.mem_univ j))
  choose d eq using top
  refine ⟨H,fun t j => d j t,fun q a => ?_⟩
  funext j
  change d j (signature H (wire (packed q) a)) = _
  rw [eq]
  apply decide_eq_decide.mpr
  change s.reader.answers (source (wire (packed q) a)) (get j (wire (packed q) a)) = true ↔ _
  rw [s.correct,read]
  simp only [source,wire,packed,pairFst_pair,yes]

theorem exact_read {q : Query} {B : Panel 7} {h : ℕ} {d : List ℕ → Filling}
    (works : ∀ i, d (obs h (packed q) (B i)) = liveRow q (B i)) :
    readRows q B h d = truthRow q B :=
  funext fun i => works (e i)

theorem must_rise {k h : ℕ} {q : Query} {B : Panel 7} (sq : Square k q B)
    (d : List ℕ → Filling) (one : total K15Code.f (readRows q B h d) = 1) : k < h := by
  by_contra! le
  obtain ⟨drop,agree⟩ := signature_refines le
  have same : readRows q B k (d ∘ drop) = readRows q B h d :=
    funext fun i => congrArg d (agree (wire (packed q) (B (e i))))
  have off := (spatial q B k sq).2 (d ∘ drop)
  rw [same,one] at off
  contradiction

/-- This is the explicit 0/1 outcome of the proposed round trip. A single
large level works for all returned certificates that actually exist. -/
theorem same_board (equal : P = NP) :
    ∃ (h : ℕ) (d : List ℕ → Filling), ∀ k : ℕ, ∃ F ∈ FP, ∀ x ∈ Board.language k,
      let q := Board.root x
      let B := Board.grid (F x)
      Square k q B ∧ (∀ c, total K15Code.f (readRows q B k c) = 0) ∧
      total K15Code.f (readRows q B h d) = 1 ∧ k < h := by
  obtain ⟨h,d,read⟩ := uniform_read equal
  refine ⟨h,d,fun k => ?_⟩
  obtain ⟨F,fp,works⟩ := ReturnSearch.panel equal k
  refine ⟨F,fp,fun x pos => ?_⟩
  dsimp only
  have sq := (works x pos).1
  have one : total K15Code.f (readRows (Board.root x) (Board.grid (F x)) h d) = 1 := by
    rw [exact_read (fun i => read _ _)]
    exact (spatial _ _ _ sq).1
  exact ⟨sq,(spatial _ _ _ sq).2,one,must_rise sq d one⟩

/-- Equality of the two reports after returning, even only up to a
decoder, would give the desired contradiction. It is a separate premise. -/
theorem cannot_descend {q : Query} {B : Panel 7} {k h : ℕ} (sq : Square k q B)
    (d : List ℕ → Filling) (one : total K15Code.f (readRows q B h d) = 1) :
    ¬ ∃ D : List ℕ → List ℕ, ∀ i,
      obs h (packed q) (B i) = D (obs k (packed q) (B i)) := by
  rintro ⟨D,eq⟩
  have same : readRows q B k (d ∘ D) = readRows q B h d :=
    funext fun i => congrArg d (eq (e i)).symm
  have off := (spatial _ _ _ sq).2 (d ∘ D)
  rw [same,one] at off
  contradiction

theorem k15_normal (L : Language) :
    L ∈ SigmaP 2 ↔ ∃ p q R, R ∈ P ∧ L = KernelNormal.stack K15Code.f p q R :=
  KernelNormal.normal_form odd_k15 L

theorem original_fold (f : Filling) (G : LocalNatural.Block) :
    LocalNatural.total f G = SecondExchange.total f G := rfl

end
end BarrierRoundTrip.Observations

#print axioms BarrierRoundTrip.Observations.uniform_read
#print axioms BarrierRoundTrip.Observations.same_board
#print axioms BarrierRoundTrip.Observations.cannot_descend
#print axioms BarrierRoundTrip.Observations.k15_normal
#print axioms BarrierRoundTrip.Observations.original_fold
