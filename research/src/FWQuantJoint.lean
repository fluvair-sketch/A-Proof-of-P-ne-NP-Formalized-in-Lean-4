import FWQuantEnd

/-! Restore the original kernel of a prescribed supply. The conversion
    changes only the proof of the first identity, not the signal maps. -/
namespace FinalWeave.QuantJoint
open PNP.Replay (Slot Book Run Bill Accurate)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec)
open QuantDirection (Tests visible evenTrials cover)
open QuantRows (cheap handles)
open KnotRoundTrip.Next Coast.Native
open scoped Classical
noncomputable section
variable {u k : ℕ} (s : Supply) (r : Run (3*u))
    {S U : Finset (Slot (3*u))} {i j h : Slot (3*u)}

def restore (s : Supply) (w : Book (3*u)) : Joint s u where
  run := w.run
  first := {
    count := w.first.count
    parts := w.first.parts
    G := w.first.G
    L := w.first.L
    identity := (congrArg (fun M => M+w.run.F-w.run.Zhat)
      (PNP.KernelTensor.matrix_eq s.legal u)).trans w.first.identity
  }
  second := w.second

theorem same (w : Book (3*u)) : (restore s w).toBook=w := rfl

theorem exact (R : Tests (3*u)) (legal : evenTrials R)
    (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uh : h∉U)
    (pos : 0<u) (bits : 4*(3*u)≤k) :
    (∀ w : Joint s u, w.run=r → w.precise k →
      visible w.toBook S U R → k*2^(3*u)<w.charge k) ↔ cover R S U := by
  rw [←QuantDirection.exact r R legal inside si sj uj uh (by omega) bits]
  exact ⟨fun all w => all (restore s w),fun all w => all w.toBook⟩

theorem order (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uh : h∉U)
    (pos : 0<u) (p : Bits) (gap : 2*Shore.width p ≤ 2^(3*u)-3) :
    (∀ x y, ∃ w : Joint s u, w.run=r ∧
        (∀ k, w.precise k ∧ w.charge k=k*2^(3*u)) ∧ handles p S U x y w.toBook) ∧
    ¬∃ w : Joint s u, w.run=r ∧ (∀ k, w.precise k ∧ w.charge k=k*2^(3*u)) ∧
      ∀ x y, handles p S U x y w.toBook := by
  obtain ⟨may,no⟩ := QuantRows.order r inside si sj uj uh (by omega) p gap
  constructor
  · intro x y
    obtain ⟨w,⟨hr,hp⟩,ok⟩ := may x y
    exact ⟨restore s w,hr,hp,ok⟩
  rintro ⟨w,hr,hp,ok⟩
  exact no ⟨w.toBook,⟨hr,hp⟩,ok⟩

/-- The row-count threshold also applies to a finite menu of translations:
    each translation may use a different pair of rows for each test. -/
theorem finite_menu {ι : Type} (L : Finset ι) (l : ℕ)
    (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uh : h∉U)
    (pos : 0<u)
    (few : L.card*2^(2*l) < 3*2^(2^(3*u)-3))
    (x y : ι → Bits → Bits → Vec (3*u)) :
    ∃ w : Joint s u, w.run=r ∧ (∀ k, w.precise k ∧ w.charge k=k*2^(3*u)) ∧
      ∀ a∈L, ∀ i j : Bits, i.length=l → j.length=l →
        Mask.mass (x a i j)=0 → Mask.mass (y a i j)=0 →
        QuantSwap.solves w.toBook S U (x a i j) (y a i j) := by
  let W := Coast.Native.words l
  have num : (L ×ˢ (W ×ˢ W)).card < 3*2^(2^(3*u)-3) := by
    rw [Finset.card_product,Finset.card_product,
      show W.card=2^l from CoastlineQ.Own.Cylinder.card l,
      ←pow_add,←two_mul]
    exact few
  obtain ⟨B,eq,fee,all⟩ := QuantRows.smaller r inside si sj uj uh (by omega)
    (L ×ˢ (W ×ˢ W)) num (fun t => x t.1 t.2.1 t.2.2) (fun t => y t.1 t.2.1 t.2.2)
  exact ⟨restore s B,eq,fee,fun a mem i j t m => all (a,i,j)
    (Finset.mem_product.mpr ⟨mem,Finset.mem_product.mpr
      ⟨(Coast.Native.words_iff l i).mpr t,
        (Coast.Native.words_iff l j).mpr m⟩⟩)⟩

end
end FinalWeave.QuantJoint
#print axioms FinalWeave.QuantJoint.same
#print axioms FinalWeave.QuantJoint.exact
#print axioms FinalWeave.QuantJoint.order
#print axioms FinalWeave.QuantJoint.finite_menu
