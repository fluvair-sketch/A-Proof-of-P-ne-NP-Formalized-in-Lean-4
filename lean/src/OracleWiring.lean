import OracleDiagonal
import Mathlib.Data.List.OfFn

/-! Addressing for the two types of queries. The leading bit 1 selects
the row and column bits of a panel. The leading bit 0 is left for a
fixed auxiliary interface, e.g. a fixed oracle or bits of field answers. -/
namespace BarrierRoundTrip.Wiring
open OracleDiagonal
open Weave.OddCube (Corner Filling Odd origin)
open ProjectedDensity (project)
open HiddenPanel (panel route ShortSpec)
open scoped Classical
noncomputable section

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]
abbrev W := List Bool
abbrev Port (K : ι → Type) := W → Tree K

def joined (i : ι) (aux : Port K) : Port K
  | false :: z => aux z
  | true :: a :: b :: c :: d :: g :: h :: w =>
    Tree.bit w.length i (a,b,c) (d,g,h) w.get Tree.leaf
  | _ => .leaf false

omit [∀ i, Field (K i)] in
private theorem wellFormed [∀ i, Field (K i)] [∀ i, Fintype (K i)] (i : ι) (n : ℕ)
    (r s : Corner) (w : ProjectedDensity.Witness n) :
    (Tree.bit (K:=K) n i r s w Tree.leaf).depth ≤ 1 := by
  rw [Tree.bit,Tree.depth]
  apply Nat.succ_le_succ
  exact Finset.sup_le fun z _ => by split <;> exact le_rfl

theorem depth [∀ i, Fintype (K i)] (i : ι) (aux : Port K)
    (one : ∀ z, (aux z).depth ≤ 1) (z : W) : (joined i aux z).depth ≤ 1 := by
  unfold joined
  split
  · apply one
  · apply wellFormed
  · exact Nat.zero_le _

def read (i : ι) (aux : Port K) (A : Oracle K) (z : W) := (joined i aux z).run A
def head (b : Bool) : W := [true,false,false,false,false,false,!b]
def key (A : Oracle K) (n : ℕ) : W := List.ofFn (A n).word

theorem slot_iff (i : ι) (aux : Port K) (A : Oracle K) (b : Bool) (w : W) :
    read i aux A (head b ++ w) = true ↔
      (A w.length).label = b ∧ w = key A w.length := by
  change (Tree.bit w.length i origin (false,false,!b) w.get Tree.leaf).run A = true ↔ _
  rw [Tree.run_bit]
  change panel (A w.length).label (A w.length).word origin (false,false,!b) w.get = true ↔ _
  rw [HiddenPanel.unique]
  apply and_congr
  · generalize (A w.length).label = a
    cases a <;> cases b <;> decide
  · rw [← List.ofFn_injective.eq_iff, List.ofFn_get]
    rfl

theorem exact_witness (i : ι) (aux : Port K) (A : Oracle K) (n : ℕ) (b : Bool) (w : W) :
    (w.length = n ∧ read i aux A (head b ++ w) = true) ↔
      (A n).label = b ∧ w = key A n := by
  rw [slot_iff]
  constructor
  · rintro ⟨rfl,h⟩
    exact h
  · rintro ⟨h,rfl⟩
    have len : (key A n).length = n := List.length_ofFn
    rw [len]
    exact ⟨rfl,h,rfl⟩

theorem short_spec (i : ι) (aux : Port K) (A : Oracle K) (n : ℕ)
    {f : Filling} (hf : Odd f) :
    let T := panel (A n).label (A n).word
    (∃ w : W, w.length = n ∧ read i aux A (head true ++ w) = true) ↔
      ShortSpec T ∧ LocalNatural.total f (project T) = 1 := by
  dsimp only
  simp only [exact_witness,HiddenPanel.short_panel,HiddenPanel.outcome hf]
  exact ⟨fun ⟨_,h,_⟩ => ⟨h,h⟩,fun h => ⟨_,h.1,rfl⟩⟩

end
end BarrierRoundTrip.Wiring

#print axioms BarrierRoundTrip.Wiring.depth
#print axioms BarrierRoundTrip.Wiring.exact_witness
#print axioms BarrierRoundTrip.Wiring.short_spec
