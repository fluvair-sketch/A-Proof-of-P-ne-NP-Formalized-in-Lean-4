import PNP.Checked
import WeavingAttainment
import WeavingOrder

/-!
# Minimal manuscript entry point

The top-level statement below keeps the author's original R1 as a proposition.
It imports neither the proposed answer nor any open obligation. A predicate K
on a run can express retaining any statistic of an intermediate history.
-/
namespace WeavingPaper
open PNP PNP.Replay PNP.ArithmeticTransfer PNP.Weaving
noncomputable section

variable {E n q : ℕ}

/-- A precise one-column book attaining the lower bound on the given run. -/
theorem on_every_run (r : Run E) (hE : 1 ≤ E) (hq : 4*E ≤ q) :
    IsLeast {c : ℕ | ∃ u : Book E, u.run=r ∧ Accurate u q ∧ u.total q=c}
      (q*2^E) ∧
    ∃ u : Book E, u.run=r ∧ Accurate u q ∧
      width u.first + width u.second=1 ∧ overhead u.first=q*(2^E-1) ∧
      u.total q=q*2^E ∧ ∃ i j, |(u.first.L+u.second.L) i j| = 1/(2:ℝ)^q := by
  obtain ⟨run,good,col,fee,price,edge⟩ := Column.settlement q r
  refine ⟨⟨⟨Column.book q r,run,good,price⟩,?_⟩,
    Column.book q r,run,good,col,fee,price,edge hE⟩
  rintro c ⟨u,_,precise,rfl⟩
  exact total_lower u hE hq precise

/-- This inverse transport only uses equality of the actual source matrix. -/
theorem attach (s : Supply) (u : Book (3*n)) :
    ∃ v : Joint s n, v.run=u.run ∧
      (∀ k, v.precise k ↔ Accurate u k) ∧ (∀ k, v.charge k=u.total k) ∧
      width v.first=width u.first ∧ width v.second=width u.second ∧
      v.first.L+v.second.L=u.first.L+u.second.L := by
  let first : Bill (E:=3*n) (KernelTensor.matrix s.middle n+u.run.F-u.run.Zhat) :=
    { count := u.first.count
      parts := u.first.parts
      G := u.first.G
      L := u.first.L
      identity := by rw [KernelTensor.matrix_eq s.legal]; exact u.first.identity }
  exact ⟨⟨u.run,first,u.second⟩,rfl,fun _ => Iff.rfl,fun _ => rfl,rfl,rfl,rfl⟩

/-- Compression of the history, without a constraint on the decomposition
    itself, cannot change the optimum on a nonempty collection of runs. -/
theorem history_minimum (s : Supply) (pos : 0<n) (hq : 4*(3*n) ≤ q)
    (K : Run (3*n) → Prop) (live : ∃ r, K r) :
    IsLeast {p : ℕ | ∃ v : Joint s n, K v.run ∧ v.precise q ∧ v.charge q=p}
      (q*2^(3*n)) ∧
    ∃ v : Joint s n, K v.run ∧ v.precise q ∧ v.charge q=q*2^(3*n) ∧
      width v.first+width v.second=1 ∧
      ∃ i j, |(v.first.L+v.second.L) i j|=1/(2:ℝ)^q := by
  obtain ⟨r,hr⟩ := live
  obtain ⟨u,run,ok,col,_,value,edge⟩ := (on_every_run r (by omega) hq).2
  obtain ⟨v,same,prec,cost,f,g,l⟩ := attach s u
  have kept : K v.run := by rw [same,run]; exact hr
  have paid := (cost q).trans value
  refine ⟨⟨⟨v,kept,(prec q).mpr ok,paid⟩,?_⟩,
    v,kept,(prec q).mpr ok,paid,by rw [f,g,col],by rw [l]; exact edge⟩
  rintro c ⟨w,_,a,rfl⟩
  exact joint_lower w pos hq a

theorem joint_extra_bit {s : Supply} (v : Joint s n) (pos : 0<n)
    (hq : 4*(3*n) ≤ q) (good : v.precise q)
    (bit : ∀ i j, |(v.first.L+v.second.L) i j| ≤ 1/(2:ℝ)^(q+1))
    (price : v.charge q ≤ q*2^(3*n)) :
    v.first.L+v.second.L=0 ∧ width v.first+width v.second=2^(3*n) ∧
    overhead v.first=0 ∧ overhead v.second=0 ∧ v.charge q=q*2^(3*n) :=
  extra_bit v.toBook (by omega) hq good.1 bit price

/-- Exact integer precision/width law in the original Joint type. -/
theorem joint_spectrum (s : Supply) (r : Run (3*n)) (pos : 0<n)
    (hq : 4*(3*n) ≤ q) (extra w : ℕ) :
    (∃ v : Joint s n, v.run=r ∧ v.precise q ∧
      (∀ i j, |(v.first.L+v.second.L) i j| ≤ 1/(2:ℝ)^(q+extra)) ∧
      v.charge q=q*2^(3*n) ∧ width v.first+width v.second=w) ↔
    1 ≤ w ∧ w ≤ 2^(3*n) ∧ (extra=0 ∨ w=2^(3*n)) := by
  rw [← Spectrum.spectrum r (by omega) hq]
  constructor
  · rintro ⟨v,e,a,small,price,size⟩
    exact ⟨v.toBook,e,a.1,small,price,size⟩
  rintro ⟨u,e,g,small,price,size⟩
  obtain ⟨v,run,good,cost,left,right,ls⟩ := attach s u
  have bound (i j : Slot (3*n)) : |(u.first.L+u.second.L) i j| ≤ 1/(2:ℝ)^q :=
    (small i j).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
  exact ⟨v,run.trans e,(good q).mpr ⟨g,bound⟩,by rw [ls]; exact small,
    (cost q).trans price,by rw [left,right,size]⟩

/-- Conditional separation only. R1 is exactly the original SourceTransfer. -/
theorem conditional (R1 : SourceTransfer) : Complexity.P ≠ Complexity.NP :=
  separation_of_transfer R1

end
end WeavingPaper

#print axioms WeavingPaper.history_minimum
#print axioms WeavingPaper.joint_extra_bit
#print axioms WeavingPaper.joint_spectrum
#print axioms WeavingPaper.conditional
