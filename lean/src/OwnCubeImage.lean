import OwnCubeImageData

/-! Deterministic extension-query budgets on the image of the native checks.
    The tree reads a table extension. There is no time bound on computing
    a table from circuits or on the computation between queries. -/
namespace CoastlineQ.Own.Cube.Image
open Complexity.CircuitCode
open BarrierRoundTrip
open Weave.OddCube (Corner)
open FinalWeave.Kernel (Panel)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

variable {E m n : ℕ} (b : Port.Board E) (e : Corner ↪ PNP.Replay.Slot E)
variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]

def Solves (R : ExtensionBound.Tree K (Stack.Axes m n)) :=
  ∀ (t : OnlineExtension.Table (Stack.Axes m n)) P,
    Realized b e (Stack.expand (t ∘ Stack.addr)) → OnlineExtension.Extends t P →
    (R.run P=true ↔ Stack.accepts K15Code.f (Stack.expand (t ∘ Stack.addr)))

def SparseSolves (R : ExtensionBound.Tree K (Stack.Axes m n)) :=
  ∀ (t : OnlineExtension.Table (Stack.Axes m n)) P,
    Realized b e (Stack.expand (t ∘ Stack.addr)) → Stack.few (t ∘ Stack.addr) →
    OnlineExtension.Extends t P →
    (R.run P=true ↔ Stack.accepts K15Code.f (Stack.expand (t ∘ Stack.addr)))

theorem solves_iff (can : Can b e) (R : ExtensionBound.Tree K (Stack.Axes m n)) :
    Solves b e R ↔ Stack.solves K15Code.f R :=
  ⟨fun h t P => h t P (realize b e can _),fun h t P _ => h t P⟩

theorem sparse_iff (can : Can b e) (R : ExtensionBound.Tree K (Stack.Axes m n)) :
    SparseSolves b e R ↔ Stack.sparseSolves K15Code.f R :=
  ⟨fun h t P => h t P (realize b e can _),fun h t P _ => h t P⟩

theorem query_test [∀ i, Fintype (K i)] (can : Can b e) (i : ι) (m n d : ℕ) :
    ((∃ R : ExtensionBound.Tree K (Stack.Axes m n), R.depth≤d ∧ Solves b e R) ↔
        2^(m+n+6)≤d) ∧
    ((∃ R : ExtensionBound.Tree K (Stack.Axes m n), R.depth≤d ∧ SparseSolves b e R) ↔
        (2^m+7)*(8*2^n)≤d) := by
  simp only [solves_iff b e can,sparse_iff b e can]
  exact ThreeBarriers.query_test (K:=K) i m n d

/-- Stack addresses store column before row, while a panel takes row before column. -/
def asInput (G : Panel) : OnlineExtension.Table (Stack.Axes 0 0) :=
  fun x => G (Stack.coordinates x).2.2.1 (Stack.coordinates x).2.1

theorem block_input (G : Panel) :
    block (Stack.expand (asInput G ∘ Stack.addr))=G := rfl

theorem input_block (t : OnlineExtension.Table (Stack.Axes 0 0)) :
    asInput (block (Stack.expand (t ∘ Stack.addr)))=t := by
  funext x
  let a := Stack.coordinates x
  have eq : (zeroAddress,a.2.1,a.2.2.1,zeroAddress)=a :=
    Prod.ext (address_eq a.1).symm (Prod.ext rfl (Prod.ext rfl (address_eq a.2.2.2).symm))
  exact congrArg t ((congrArg Stack.addr eq).trans (Stack.all_coord x))

def PanelSolves (R : ExtensionBound.Tree K (Stack.Axes 0 0)) :=
  ∀ C : Corner → RawCircuit, Paid b C → ∀ P, OnlineExtension.Extends (asInput (panel b e C)) P →
    (R.run P=true ↔ SecondExchange.total K15Code.f (panel b e C)=1)

def PanelSparseSolves (R : ExtensionBound.Tree K (Stack.Axes 0 0)) :=
  ∀ C : Corner → RawCircuit, Paid b C → ∀ P, Stack.few (asInput (panel b e C) ∘ Stack.addr) →
    OnlineExtension.Extends (asInput (panel b e C)) P →
    (R.run P=true ↔ SecondExchange.total K15Code.f (panel b e C)=1)

theorem panel_iff (can : Can b e) (R : ExtensionBound.Tree K (Stack.Axes 0 0)) :
    PanelSolves b e R ↔ Stack.solves K15Code.f R := by
  constructor
  · intro h t P good
    obtain ⟨C,paid,eq,test⟩ := zero_codes b e (realize b e can (Stack.expand (t ∘ Stack.addr)))
    have same : asInput (panel b e C)=t := by rw [←eq,input_block]
    rw [test]
    exact h C paid P (by rw [same]; exact good)
  intro h C _ P good
  have hit := h _ P good
  rwa [zero_iff,block_input] at hit

theorem panel_sparse_iff (can : Can b e) (R : ExtensionBound.Tree K (Stack.Axes 0 0)) :
    PanelSparseSolves b e R ↔ Stack.sparseSolves K15Code.f R := by
  constructor
  · intro h t P few good
    obtain ⟨C,paid,eq,test⟩ := zero_codes b e (realize b e can (Stack.expand (t ∘ Stack.addr)))
    have same : asInput (panel b e C)=t := by rw [←eq,input_block]
    rw [test]
    exact h C paid P (by rw [same]; exact few) (by rw [same]; exact good)
  intro h C _ P few good
  have hit := h _ P few good
  rwa [zero_iff,block_input] at hit

/-- At zero outer and inner address lengths, the actual eight circuits
    contribute one whole 8 by 8 panel. Both worst-case query depths are 64. -/
theorem zero_test [∀ i, Fintype (K i)] (can : Can b e) (i : ι) (d : ℕ) :
    ((∃ R : ExtensionBound.Tree K (Stack.Axes 0 0), R.depth≤d ∧ PanelSolves b e R) ↔ 64≤d) ∧
    ((∃ R : ExtensionBound.Tree K (Stack.Axes 0 0), R.depth≤d ∧ PanelSparseSolves b e R) ↔
      64≤d) := by
  simp only [panel_iff b e can,panel_sparse_iff b e can]
  exact ThreeBarriers.query_test (K:=K) i 0 0 d

end
end CoastlineQ.Own.Cube.Image
#print axioms CoastlineQ.Own.Cube.Image.query_test
#print axioms CoastlineQ.Own.Cube.Image.zero_test
