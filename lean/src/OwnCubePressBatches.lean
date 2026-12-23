import OwnCubePressDoors

/-! Two genuine Batch 2 objects. The first and third requests
are identical. The second changes by a single bit. Both orders,
the two-bit depth and the complete list of nonzero names coincide. -/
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

namespace Shared
open PNP.Weaving (Batch Active)
abbrev Key := PNP.Weaving.Index 2

structure Layout where
  a : Key
  b : Key
  c : Key
  nodup : [a,b,c].Nodup
  full : ∀ i, i∈[a,b,c] ↔ i≠0

theorem available : Nonempty Layout := by
  let S := (Finset.univ : Finset Key).erase 0
  have count : Fintype.card Key=4 := by
    change Fintype.card (Fin 2 → ZMod 2)=4
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rfl
  have size : S.toList.length=3 := by
    rw [Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,count]
  have all (i : Key) : i∈S.toList ↔ i≠0 := by simp [S]
  have once := S.nodup_toList
  generalize S.toList=l at all once size
  obtain _|⟨a,l⟩ := l
  · simp at size
  obtain _|⟨b,l⟩ := l
  · simp at size
  obtain _|⟨c,l⟩ := l
  · simp at size
  have nil : l=[] := by simpa using size
  subst l
  exact ⟨⟨a,b,c,once,all⟩⟩

variable (L : Layout) (z : Bits) (mode : Bool)

theorem Layout.apart (L : Layout) : L.a≠L.b ∧ L.a≠L.c ∧ L.b≠L.c := by
  have good := L.nodup
  simp at good
  exact ⟨good.1.1,good.1.2,good.2⟩

def name (i : Key) : Bits :=
  if i=L.a then [false,true] else if i=L.b then [!mode,false] else [true,true]

theorem at_a : name L mode L.a=[false,true] := by simp [name]
theorem at_b : name L mode L.b=[!mode,false] := by simp [name,Ne.symm L.apart.1]
theorem at_c : name L mode L.c=[true,true] := by
  simp [name,Ne.symm L.apart.2.1,Ne.symm L.apart.2.2]

def group : Batch 2 where
  formula := send z
  depth := 2
  pref := name L mode
  order := [L.a,L.b,L.c]
  once := L.nodup
  full := L.full
  sameDepth := by
    intro i mem
    unfold name;split
    · rfl
    split <;> rfl
  unique := by
    intro i hi j hj same
    simp at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      simp [at_a,at_b,at_c] at same ⊢

theorem live_a : Active (group L z mode) L.a ↔ z∈SAT.language := by
  simp [Active,group,at_a,truth]

theorem live_b : Active (group L z mode) L.b ↔ mode=true := by
  cases mode <;> simp [Active,group,at_b,truth]

theorem dead_c : ¬Active (group L z mode) L.c := by
  simp [Active,group,at_c,truth]

theorem only {i : Key} (on : Active (group L z false) i) : i=L.a := by
  have mem : i∈[L.a,L.b,L.c] := on.1
  simp at mem
  rcases mem with h|rfl|rfl
  · exact h
  · exact (Bool.false_ne_true ((live_b L z false).mp on)).elim
  exact (dead_c L z false on).elim

theorem exists_active : (∃ i, Active (group L z false) i) ↔ z∈SAT.language := by
  constructor
  · rintro ⟨i,h⟩
    exact (live_a L z false).mp (only L z h ▸ h)
  exact fun sat => ⟨_,(live_a L z false).mpr sat⟩

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.available
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.live_a
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.live_b
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.exists_active
