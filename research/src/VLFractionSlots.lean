import VLFractionMin
import VLFractionPairs

/-!
Complete interpolation on the actual labeled swaps and the original
two bills. This theorem is independent of the existence of any
protecting reader. The transfer to its Joint is conditional only on
the same source parameter already in that type.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
variable {E q b s n : ℕ} {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

theorem sharp (o : Slot E ≃ Port D I) (S : Finset I) (locked : Bool)
    (hq : E+1≤q) (le : b≤S.card) (small : s≤q) (ok : b=0 → s=0) :
    IsLeast (costs locked (Many.run o S) q b s) (price locked E S.card q b s) := by
  have h := (pairs o S).minimum (locked:=locked) (b:=b) (actual_run o S) hq
    (by rw [Fintype.card_coe];exact le) small ok (fun _ _ => bounded _ _)
  rwa [Fintype.card_coe] at h

def originalCosts (parent : Weaving.Supply) (locked : Bool) (t : Run (3*n)) (q b s : ℕ) :=
  {p | ∃ u : ArithmeticTransfer.Joint parent n,
    u.run=t ∧ u.precise q ∧ keeps u.toBook q b s ∧
      (locked=true → u.first.L+u.second.L=0) ∧ u.charge q=p}

theorem original_price (parent : Weaving.Supply) (o : Slot (3*n) ≃ Port D I)
    (S : Finset I) (locked : Bool) (hq : 3*n+1≤q) (le : b≤S.card)
    (small : s≤q) (ok : b=0 → s=0) :
    IsLeast (originalCosts parent locked (Many.run o S) q b s)
      (price locked (3*n) S.card q b s) := by
  obtain ⟨⟨u,⟨a,l,h,g⟩,p⟩,k⟩ := sharp o S locked hq le small ok
  refine ⟨⟨LapPrice.joint parent u,a,l,h,g,p⟩,?_⟩
  rintro _ ⟨v,t,c,s,r,rfl⟩
  exact k ⟨v.toBook,⟨t,c,s,r⟩,rfl⟩

theorem all_levels (o : Slot E ≃ Port D I) (S : Finset I)
    (hq : E+1≤q) (le : b≤S.card) (small : s≤q) (ok : b=0 → s=0) :
    let base := q*(2^E-b+S.card)
    IsLeast (costs false (Many.run o S) q b s)
      (base+if s=0 then 0 else if b=1 then q else if b=2 then min q (2*s) else s) ∧
    IsLeast (costs true (Many.run o S) q b s)
      (base+if s=0 then 0 else if b=1 then q else min q (2*s)) := by
  have a := sharp o S false hq le small ok
  have c := sharp o S true hq le small ok
  simpa [price,fee] using And.intro a c

theorem strict (o : Slot E ≃ Port D I) (S : Finset I)
    (hq : E+1≤q) (le : b≤S.card) (many : 3≤b) (lo : 0<s) (hi : s<q) :
    ∃ u : Book E, feasible false (Many.run o S) q b s u ∧
      u.total q=q*(2^E-b+S.card)+s ∧
      u.first.L+u.second.L≠0 ∧
      ∀ v : Book E, feasible true (Many.run o S) q b s v →
        u.total q+min s (q-s)≤v.total q := by
  obtain ⟨a,c⟩ := all_levels o S hq le hi.le (by omega)
  rw [ite_eq_right lo.ne',ite_eq_right (show b≠1 by omega),ite_eq_right (show b≠2 by omega)] at a
  rw [ite_eq_right lo.ne',ite_eq_right (show b≠1 by omega)] at c
  obtain ⟨u,fa,paid⟩ := a.1
  have bound (v : Book E) (h : feasible true (Many.run o S) q b s v) :
      u.total q+min s (q-s)≤v.total q := by
    have low := c.2 (show v.total q ∈ costs true (Many.run o S) q b s from ⟨v,h,rfl⟩)
    omega
  refine ⟨u,fa,paid,?_,bound⟩
  intro z
  have bad := bound u ⟨fa.1,fa.2.1,fa.2.2.1,fun _ => z⟩
  omega

def ports64 : Slot 6 ≃ Port (Fin 58) (Fin 3) :=
  Fintype.equivOfCardEq (by simp [Port,Slot])
def experiment := Many.run ports64 Finset.univ

theorem three_pairs :
    IsLeast (costs false experiment 24 3 7) 1543 ∧
    IsLeast (costs true experiment 24 3 7) 1550 ∧
    IsLeast (costs false experiment 24 2 7) 1574 ∧
    IsLeast (costs true experiment 24 2 7) 1574 ∧
    IsLeast (costs false experiment 24 1 7) 1608 ∧
    IsLeast (costs true experiment 24 1 7) 1608 := by
  have x (b : ℕ) (small : b≤3) (ge : b≠0) :=
    all_levels ports64 (Finset.univ : Finset (Fin 3)) (b:=b) (q:=24) (s:=7)
      (by decide) (by simpa using small) (by decide) (fun z => (ge z).elim)
  have a := x 3 le_rfl (by decide)
  have b := x 2 (by decide) (by decide)
  have c := x 1 (by decide) (by decide)
  simp only [Finset.card_univ,Fintype.card_fin] at a b c
  exact ⟨a.1,a.2,b.1,b.2,c.1,c.2⟩

end
end VerifierLift.Fraction
