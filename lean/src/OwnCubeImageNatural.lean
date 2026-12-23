import OwnCubeImage

/-! Count distinct tables of Boolean outcomes, with realization as a
    proposition. Different circuit descriptions of one table contribute
    only once. A separate cubic budget applies to every circuit. -/
namespace CoastlineQ.Own.Cube.Image
open Complexity.CircuitCode
open BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

variable {E : ℕ} (b : Port.Board E) (e : Corner ↪ PNP.Replay.Slot E)

abbrev Tables (m n : ℕ) := {T : Stack.Tables m n // Realized b e T}
abbrev Accepted (m n : ℕ) :=
  {T : Stack.Tables m n // Realized b e T ∧ Stack.accepts K15Code.f T}

def tableEquiv (can : Can b e) (m n : ℕ) : Tables b e m n ≃ Stack.Tables m n where
  toFun T := T.val
  invFun T := ⟨T,realize b e can T⟩
  left_inv _ := rfl
  right_inv _ := rfl

def acceptedEquiv (can : Can b e) (m n : ℕ) :
    Accepted b e m n ≃ Stack.Good K15Code.f m n where
  toFun T := ⟨T.val,T.property.2⟩
  invFun T := ⟨T.val,realize b e can T.val,T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cards (can : Can b e) (m n : ℕ) :
    Fintype.card (Accepted b e m n)=Fintype.card (Stack.Good K15Code.f m n) ∧
    Fintype.card (Tables b e m n)=Fintype.card (Stack.Tables m n) :=
  ⟨Fintype.card_congr (acceptedEquiv b e can m n),Fintype.card_congr (tableEquiv b e can m n)⟩

theorem natural_test (can : Can b e) (m : ℕ → ℕ) (poly : ∃ d N : ℕ, ∀ n ≥ N, m n ≤ n^d) :
    (∀ c : ℕ, ∃ N, ∀ n ≥ N, Fintype.card (Accepted b e (m n) n) *
      2^(c*(m n+n+6)) < Fintype.card (Tables b e (m n) n)) ∧
    ∀ m n, Realized b e (Stack.E m n) ∧ Stack.accepts K15Code.f (Stack.E m n) := by
  obtain ⟨thin,simple⟩ := ThreeBarriers.natural_test m poly
  refine ⟨fun c => ?_,fun m n => ⟨realize b e can _,simple m n⟩⟩
  obtain ⟨N,after⟩ := thin c
  refine ⟨N,fun n large => ?_⟩
  obtain ⟨good,all⟩ := cards b e can (m n) n
  rw [good,all]
  exact after n large

/-- At zero address lengths there are precisely eight independent circuit
    choices, each giving the values for an entire row on the fixed checks. -/
theorem realized_zero_iff (T : Stack.Tables 0 0) :
    Realized b e T ↔ ∃ C : Corner → RawCircuit, Paid b C ∧ block T=panel b e C := by
  constructor
  · intro h
    obtain ⟨C,paid,eq,_⟩ := zero_codes b e h
    exact ⟨C,paid,eq⟩
  rintro ⟨C,paid,eq⟩ a i v
  refine ⟨C i,(paid i).1,(paid i).2,fun j => ?_⟩
  rw [address_eq a,address_eq v]
  change _ ↔ block T i j=true
  rw [eq,panel,decide_eq_true_iff]

def blockEquiv : Stack.Tables 0 0 ≃ LocalNatural.Block where
  toFun := block
  invFun G := fun _ i j _ => G i j
  left_inv T := by
    funext a i j v
    rw [address_eq a,address_eq v]
    rfl
  right_inv _ := rfl

private theorem local_iff (T : Stack.Tables 0 0) :
    Stack.accepts K15Code.f T ↔ LocalNatural.total K15Code.f (block T)=1 := by
  rw [ThreeBarriers.same_fold,zero_iff]

def acceptedBlockEquiv : Stack.Good K15Code.f 0 0 ≃
    {G : LocalNatural.Block // LocalNatural.total K15Code.f G=1} where
  toFun T := ⟨block T.val,(local_iff T.val).mp T.property⟩
  invFun G := ⟨blockEquiv.symm G.val,(local_iff _).mpr G.property⟩
  left_inv T := Subtype.ext (blockEquiv.left_inv T.val)
  right_inv _ := rfl

/-- Seven free entries in each of eight columns determine the remaining row. -/
theorem zero_density :
    Fintype.card (Stack.Good K15Code.f 0 0)=2^56 ∧ Fintype.card (Stack.Tables 0 0)=2^64 := by
  rw [Fintype.card_congr acceptedBlockEquiv,Fintype.card_congr blockEquiv]
  exact LocalNatural.density SecondExchange.odd_k15

theorem native_density (can : Can b e) :
    Fintype.card (Accepted b e 0 0)=2^56 ∧ Fintype.card (Tables b e 0 0)=2^64 := by
  obtain ⟨good,all⟩ := cards b e can 0 0
  exact ⟨good.trans zero_density.1,all.trans zero_density.2⟩

end
end CoastlineQ.Own.Cube.Image
#print axioms CoastlineQ.Own.Cube.Image.cards
#print axioms CoastlineQ.Own.Cube.Image.natural_test
#print axioms CoastlineQ.Own.Cube.Image.realized_zero_iff
#print axioms CoastlineQ.Own.Cube.Image.zero_density
#print axioms CoastlineQ.Own.Cube.Image.native_density
