import FWSquareExtra
import OwnCubeWeave

/-! Take the original archived execution at twice the requested exponent.
    Restrict its board by injection, keeping every clock, round and
    actual answer for those slots. The full transcript is unchanged. -/
namespace FinalWeave.SourceScale
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own
open CoastlineQ.Own.Cube (forcedSet)
open CoastlineQ.Own.Cube.Bundle (Record Process Output)
open PNP.Weaving (Supply)
open PNP.Replay (Slot)
noncomputable section

variable {E F j l : ℕ} {m : Cube.Machines} {q : Process m} {A : TM j}

def restrict (b : Port.Board E) (e : Slot F ↪ Slot E) : Port.Board F where
  page := b.page
  valid := b.valid
  codes := fun i => b.codes (e i)
  base := b.base
  site := fun i => b.site (e i)
  row := fun i => b.row (e i)
  short := fun i => b.short (e i)
  formed := fun i => b.formed (e i)
  single := fun i => b.single (e i)
  sites := b.sites.comp e.injective
  distinct := b.distinct.comp e.injective
  width := fun i => b.width (e i)
  exactRow := fun i => b.exactRow (e i)

theorem keep {b : Port.Board E} (r : Record q A l b) (e : Slot F ↪ Slot E) :
    ∃ w : Record q A l (restrict b e),
      ∀ i, w.clock i=r.clock (e i) ∧ w.atRound i=r.atRound (e i) ∧ w.code i=r.code (e i) := by
  have pos : (Finset.univ : Finset (Slot F)).Nonempty :=
    ⟨⟨0,Nat.two_pow_pos _⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,best⟩ := Finset.exists_max_image Finset.univ (fun i => r.clock (e i)) pos
  have last (i : Slot F) (diff : i≠a) : r.clock (e i)<r.clock (e a) :=
    lt_of_le_of_ne (best i (Finset.mem_univ _)) (fun h => diff (e.injective (r.injective h)))
  refine ⟨⟨fun i => r.clock (e i),r.injective.comp e.injective,fun i => r.step (e i),
    fun i => r.atRound (e i),fun i => r.before (e i),fun i => r.code (e i),
    fun i => r.current (e i),fun i => r.row (e i),fun i => r.correct (e i),
    fun i => r.wf (e i),a,last⟩,fun i => ⟨rfl,rfl,rfl⟩⟩

theorem family (s : Supply) :
    ∃ (m : Cube.Machines) (q : Process m) (N : ℕ), ∀ u ≥ N,
      ∃ (l n : ℕ) (B : Port.Board (3*u)) (T : Finset Bits),
        Shore.real m.A l ∧ B.page=Shore.page m.A l ∧ Nonempty (Record q m.A l B) ∧
        Output m q B.page n T ∧
        (2^(3*u))^2+1 ≤ (forcedSet B.page).card ∧ (forcedSet B.page).card<n := by
  obtain ⟨m,q,G,K,N,_,_,_,all⟩ := Cube.Weave.joint s
  refine ⟨m,q,N,fun u hu => ?_⟩
  obtain ⟨x,b,y,n,T,r,stage⟩ := all (2*u) (by omega)
  have le : 2^(3*u) ≤ (2:ℕ)^(3*(2*u)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  let e : Slot (3*u) ↪ Slot (3*(2*u)) :=
    ⟨Fin.castLE le,fun _ _ eq => Fin.ext (congrArg (@Fin.val (2^(3*(2*u)))) eq)⟩
  obtain ⟨w,_⟩ := keep r e
  have trail : Output m q b.page n T := by rw [stage.packet];exact stage.trail
  have large : (2^(3*u))^2+1 ≤ (forcedSet b.page).card := by
    rw [←pow_mul,show 3*u*2=3*(2*u) by omega]
    exact stage.entries.1
  exact ⟨x.val,n,restrict b e,T,x.property,stage.packet,⟨w⟩,trail,large,stage.entries.2⟩

theorem actual (s : Supply) (L : ℕ) :
    ∃ (m : Cube.Machines) (q : Process m) (l u n : ℕ) (B : Port.Board (3*u)) (T : Finset Bits),
      L≤u ∧ 0<u ∧ Shore.real m.A l ∧ B.page=Shore.page m.A l ∧
      Nonempty (Record q m.A l B) ∧ Output m q B.page n T ∧
      (2^(3*u))^2+1 ≤ (forcedSet B.page).card ∧ (forcedSet B.page).card<n := by
  obtain ⟨m,q,N,all⟩ := family s
  obtain ⟨l,n,B,T,allAt⟩ := all (max N (L+1)) (le_max_left _ _)
  exact ⟨m,q,l,max N (L+1),n,B,T,by omega,by omega,allAt⟩

end
end FinalWeave.SourceScale

#print axioms FinalWeave.SourceScale.keep
#print axioms FinalWeave.SourceScale.family
#print axioms FinalWeave.SourceScale.actual
