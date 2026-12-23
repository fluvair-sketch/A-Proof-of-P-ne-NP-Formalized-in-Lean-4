import FWThreeMenu
import FWShoreTen

/-! Obtain the actual large page from the size of the marked comparison.
    All eleven groups and the seven marked alternatives occur on it. -/
namespace FinalWeave.Three
open Complexity KnotRoundTrip.Next
open KnotRoundTrip.Next.Coast.Native (Bits width)
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube (forcedSet)
open ShoreGuard
open PNP.Weaving (Supply)
open PNP.Replay (Slot)
open BarrierRoundTrip
open scoped Classical
noncomputable section

def threshold (B : ℕ) :=
  ((Finset.range B).biUnion words).sup (fun p => (forcedSet p).card) + 1

theorem scale_size {p : Bits} {u n B : ℕ} (high : threshold B ≤ u)
    (P : Pairs p n) (f : Slot (3*u) → Pairs.Input n) (inj : Function.Injective f) :
    B ≤ p.length := by
  have cap : 2^(3*u) ≤ (2:ℕ)^n := by
    simpa [Slot,Pairs.Input] using Fintype.card_le_of_injective f inj
  have e := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap
  let r : Fin n → ↥(forcedSet p) := fun i => ⟨P.row i false,P.required i false⟩
  have ir : Function.Injective r := fun i k h =>
    (P.different i false k false (congrArg Subtype.val h)).1
  have num : n ≤ (forcedSet p).card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective r ir
  by_contra! short
  have mem : p ∈ (Finset.range B).biUnion words :=
    Finset.mem_biUnion.mpr ⟨p.length,Finset.mem_range.mpr short,word_iff.mpr rfl⟩
  have bound := Finset.le_sup (f:=fun z => (forcedSet z).card) mem
  have u_le : u ≤ n := by omega
  unfold threshold at high
  exact (Nat.not_succ_le_self _) (high.trans (u_le.trans (num.trans bound)))

theorem large_scene {j l B : ℕ} {s : Supply} {d : Gate} {A : TM j}
    (h : scene s (threshold B) d A l) : B ≤ (Shore.page A l).length := by
  obtain ⟨_,u,n,R,c,P,f,a,w,high,_,_,_,_,inj,_⟩ := h
  exact scale_size high P f inj

theorem fresh (s : Supply) {g : Bits → Bits} {d : Gate}
    (built : ∀ x, Thread.Built x (g x)) (cheap : ExactGate g d) :
    ∃ (j : ℕ) (A : TM j) (l : ℕ), scene s (threshold 1024) d A l ∧
      1024 ≤ (Shore.page A l).length ∧
      let P := Select.packet A l
      (∃ G : Finset Links, G.card=11 ∧ ∀ S∈G, kind P S) ∧
      ∀ G : Finset Links, G.card≤10 → (∀ S∈G, kind P S) →
        ∃ I : List (Fin (width P.w)), I.length=G.card ∧ priced A l (ShoreFeature.wires I) ∧
          (∀ S∈G, ¬S ⊆ joins P (ShoreFeature.wires I)) ∧
          ∃ T, kind P T ∧ T∉G ∧ T ⊆ joins P (ShoreFeature.wires I) ∧
            T.card ≤ 6 * 2^G.card + 1 := by
  obtain ⟨j,A,l,h,_⟩ := simultaneous s (threshold 1024) built cheap
  have big := large_scene h
  exact ⟨j,A,l,h,big,many_groups h.1 big 11 le_rfl,escape_ten h.1 big⟩

end
end FinalWeave.Three
#print axioms FinalWeave.Three.scale_size
#print axioms FinalWeave.Three.large_scene
#print axioms FinalWeave.Three.fresh
