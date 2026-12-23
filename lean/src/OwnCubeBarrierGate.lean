import OwnCubeSynthesis

/-! The proposed exit, separated from its missing premise. Preserving
the value 1 on the retained eight by eight plate and repairing just
the specified early rows are incompatible for one common rule. The
proof of the incompatibility does not cite Core.whole, a negative
Q answer, or an unpriced implementation of the rule. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity
open KnotRoundTrip.Next Feedback.Native
open Context Bundle Port PNP.Replay
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (SourceTransfer)
open BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

variable {j E l u n K : ℕ} {m : Machines} {q : Process m}
    {A : TM j} {b : Board E} {a : Supply}
    {G : W → W} {x : Qualified m.A} {y : W} {T : Finset W}

local notation "o" => Weave.OddCube.origin

def Restored (s : Record q A l b) (e : Corner ↪ Slot E) :=
  let P := Select.packet A l
  ∃ f : Rule s.Early, Reliable P (Shore.page A l).length f ∧
    (∀ i : s.Early, Pinned.GoodAt P (mix P f s.earlier) (b.row i)) ∧
    SecondExchange.total K15Code.f (result s e f)=1

theorem must_turn (s : Record q A l b) (e : Corner ↪ Slot E)
    (big : 4096≤(Shore.page A l).length) (atLast : e o=s.last) :
    ¬Restored s e := by
  rintro ⟨f,law,old,unit⟩
  have ordered : Ordered A l s.earlier (fun i => s.clock i)
      (fun i => b.row i) s.finalCode (b.row s.last) (s.clock s.last) :=
    ⟨big,fun i => ⟨s.wf i,(s.correct i).1⟩,fun i => s.step _,fun i => s.correct _,
      s.step _,s.correct _,s.wf _,fun i => s.latest _ i.property⟩
  have yes : Passes (Select.packet A l) f (s.code (e o)) := by
    rw [atLast]; exact ordered.diag law old
  exact (column s e law yes).2 unit

variable {b : Board (3*u)} {s : Record q m.A x.val b} {e : Corner ↪ Slot (3*u)}
    {d : Dialogue Bool (2^(3*u)-1) 0}

/-- All tests are on the selected plate image. Each circuit
in an image presentation pays its own cubic allowance. The tree
depth refers to extension queries after presenting a table. -/
theorem direct_checks (joint : Aligned a m q G K u x b y n T s e d)
    {ι : Type} {L : ι → Type} [∀ i, Field (L i)] [∀ i, Fintype (L i)] (i : ι)
    (v : ℕ → ℕ) (poly : ∃ c N : ℕ, ∀ n≥N, v n≤n^c) (U : BooleanOracle) :
    ThreeBarriers.PublicForm Shore.Q ∧ Shore.Q∈Complexity.P ∧
    ¬ThreeBarriers.OracleExport U ∧
    (∀ c : ℕ, ∃ N, ∀ n≥N, Fintype.card (Image.Accepted b e (v n) n) *
      2^(c*(v n+n+6)) < Fintype.card (Image.Tables b e (v n) n)) ∧
    (∀ h k, Image.Realized b e (Stack.E h k) ∧ Stack.accepts K15Code.f (Stack.E h k)) ∧
    ∀ h k cost,
      ((∃ R : ExtensionBound.Tree L (Stack.Axes h k), R.depth≤cost ∧ Image.Solves b e R)
        ↔ 2^(h+k+6)≤cost) ∧
      ((∃ R : ExtensionBound.Tree L (Stack.Axes h k), R.depth≤cost ∧ Image.SparseSolves b e R)
        ↔ (2^h+7)*(8*2^k)≤cost) := by
  have can := joint.joint.table
  have publicForm := Public.level.1
  have cheap := (ThreeBarriers.public_round_trip (Source.supply ⟨a⟩) Shore.Q).mp publicForm
  obtain ⟨thin,simple⟩ := Image.natural_test b e can v poly
  exact ⟨publicForm,cheap,ThreeBarriers.forbidden_export U,thin,simple,
    fun h k cost => Image.query_test b e can i h k cost⟩

/-- A statement to prove, not a postulate and not a consequence
of the three checks above. Its logical strength is exposed below. -/
def Bridge :=
  ∀ a : Supply, ∃ (m : Machines) (q : Process m) (G : W → W) (K u : ℕ) (x : Qualified m.A)
    (b : Board (3*u)) (y : W) (n : ℕ) (T : Finset W) (s : Record q m.A x.val b)
    (e : Corner ↪ Slot (3*u)) (d : Dialogue Bool (2^(3*u)-1) 0),
      Aligned a m q G K u x b y n T s e d ∧ 4096≤(Shore.page m.A x.val).length ∧
        Restored s e

theorem strength : Bridge ↔ SourceTransfer := by
  rw [PNP.ArithmeticTransfer.source_iff_no_supply]
  constructor
  · rintro force ⟨a⟩
    obtain ⟨m,q,G,K,u,x,b,y,n,T,s,e,d,h,large,both⟩ := force a
    exact must_turn s e large h.latest both
  exact fun absent a => (absent ⟨a⟩).elim

theorem relative (U : BooleanOracle) :
    Bridge ↔ (Nonempty Supply → ThreeBarriers.OracleExport U) :=
  strength.trans (Public.export_strength U).symm

theorem status : Bridge ↔ Complexity.P≠Complexity.NP :=
  strength.trans BarrierRoundTrip.Positive.Lap.r1_strength

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.direct_checks
#print axioms CoastlineQ.Own.Cube.Plate.must_turn
#print axioms CoastlineQ.Own.Cube.Plate.strength
#print axioms CoastlineQ.Own.Cube.Plate.status
