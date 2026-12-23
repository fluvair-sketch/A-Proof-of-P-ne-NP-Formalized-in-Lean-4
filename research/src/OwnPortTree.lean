import OwnPortFormula
import OwnPortProtocol

/-! The same 3CNF works for every split between raw bit probes
and contextual yes/no queries. After the equal-length code prefix,
the next E bits are the index, followed by the actual failed row. -/
namespace CoastlineQ.Own.Port.Board
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next
open PNP.Replay
open PNP.PrefixLanguage (Live)
open Needle (Bits)
open scoped Classical
noncomputable section

variable {E : ℕ} (b : Board E)

def name (i : Slot E) := Nat.toBits E i.val

theorem name_size (i : Slot E) : (name i).length=E := Nat.length_toBits _ _

theorem name_inj : Function.Injective (name (E:=E)) := by
  intro i j eq
  have e := congrArg Nat.fromBits eq
  rw [name,name,Nat.fromBits_toBits i.isLt,Nat.fromBits_toBits j.isLt] at e
  exact Fin.ext e

def label (i : Slot E) := name i ++ b.row i
def depth := E+Shore.width b.page
def commonCNF := b.boardFormula b.label b.depth

theorem label_size (i : Slot E) : (b.label i).length=b.depth := by
  rw [label,List.length_append,name_size,b.width,depth]

theorem legal : b.commonCNF.Is3CNF ∧ b.commonCNF.length=2^E*b.depth+1 :=
  ⟨b.boardSyntax _ _,b.boardSize _ _⟩

theorem extension_iff (i : Slot E) (v : Bits) (small : v.length≤b.depth) :
    Live b.commonCNF.encode ((b.codes i).encode++v) ↔ v <+: b.label i :=
  b.boardTree b.label b.depth b.label_size i v small

theorem top (i : Slot E) (v : Bits) (small : v.length≤E) :
    Live b.commonCNF.encode ((b.codes i).encode++v) ↔ v <+: name i := by
  rw [b.extension_iff i v (small.trans (Nat.le_add_right ..)),label,
    List.prefix_iff_eq_take,List.prefix_iff_eq_take]
  rw [List.take_append_of_le_length (small.trans_eq (name_size i).symm)]

theorem leaf (i k : Slot E) :
    Live b.commonCNF.encode ((b.codes i).encode++b.label k) ↔
      Shore.rawTest b.page (b.codes i).encode (b.row k)≠[true] := by
  rw [b.extension_iff _ _ (b.label_size k).le,b.exactRow,b.distinct.eq_iff,List.prefix_iff_eq_take,
    b.label_size k,←b.label_size i,List.take_length]
  constructor
  · intro h
    have q := congrArg (List.take E) h
    rw [label,label,List.take_left' (name_size _),List.take_left' (name_size _)] at q
    exact name_inj q
  rintro rfl;rfl

theorem initial (i : Slot E) : Live b.commonCNF.encode (b.codes i).encode := by
  have x := b.top i [] (Nat.zero_le _)
  simpa using x.mpr List.nil_prefix

def sectionAt (E : ℕ) (v : Bits) := Finset.univ.filter (fun i : Slot E => v <+: name i)

theorem room (E : ℕ) (v : Bits) :
    (sectionAt E v).card≤2^(E-v.length) := by
  let g := fun i : Slot E => (name i).drop v.length
  have bound : (sectionAt E v).image g ⊆ Coast.Native.words (E-v.length) := by
    intro u h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (Coast.Native.words_iff _ _).mpr (by rw [show g i=_ from rfl,List.length_drop,name_size])
  have inj : Set.InjOn g ↑(sectionAt E v) := by
    intro i x j y eq
    have h := List.prefix_iff_eq_take.mp (Finset.mem_filter.mp x).2
    have k := List.prefix_iff_eq_take.mp (Finset.mem_filter.mp y).2
    apply name_inj
    exact (List.take_append_drop v.length (name i)).symm.trans
      ((congrArg₂ (· ++ ·) (h.symm.trans k) eq).trans (List.take_append_drop _ _))
  have price := Finset.card_le_card bound
  rwa [Finset.card_image_of_injOn inj,Cylinder.card] at price

theorem probe {i k : Slot E} : (b.codes i).encode[b.site k]?=some false ↔ i=k := by
  by_cases e : i=k
  · subst k;exact iff_of_true (b.single i).2.1 rfl
  rw [(b.single i).2.2.2 _ (fun h => e (b.sites h.symm)),(b.single k).2.2.1]
  simp [e]

end
end CoastlineQ.Own.Port.Board
#print axioms CoastlineQ.Own.Port.Board.legal
#print axioms CoastlineQ.Own.Port.Board.leaf
#print axioms CoastlineQ.Own.Port.Board.room
