import VLStateControl

/-!
The result in the unchanged Joint type. An extra retention condition
can force one unit above the original floor; the original request
requires a value strictly below it. The numerical screen in the last
theorem is an explicit hypothesis, not a trusted native computation.
-/
namespace VerifierLift.Raw
noncomputable section
open scoped Classical
open PNP Replay BarrierRoundTrip
open Single (number pass)
variable {m d L : ℕ}

theorem interface (parent : Weaving.Supply) (big : 2≤m) (d L : ℕ) :
    let n := scale m L
    let q := Q m L
    let t := run m d L
    0<n ∧ 4*(3*n)≤q ∧
    IsLeast {p | ∃ u : ArithmeticTransfer.Joint parent n, u.run=t ∧
      u.precise q ∧ u.charge q=p} (base m L) ∧
    IsLeast (Fraction.originalCosts parent false t q (number m) 1)
      (base m L+if pass m d L=0 then 1 else 0) := by
  obtain ⟨x,y,p,_⟩ := legal m L
  have a := ordinary m d L
  refine ⟨x,y,⟨⟨LapPrice.joint parent (Residue.fixed (run m d L)),rfl,a.1,a.2.1⟩,?_⟩,?_⟩
  · rintro _ ⟨u,_,c,rfl⟩
    exact Window.joint u p c
  · have h := held (z:=0) (three big) d L
    have eq := book_to_joint (n:=scale m L) (q:=Q m L) (b:=number m) (s:=1) parent
      (run m d L)
    refine (congrArg (fun v : Set ℕ => IsLeast v
      (base m L+if pass m d L=0 then 1 else 0)) eq).mpr ?_
    unfold allowed at h
    simp only [Nat.sub_zero,Nat.le_zero,Nat.zero_sub,mul_zero,zero_add] at h
    exact h

theorem price_step (big : 2≤m) (d L : ℕ) :
    IsLeast (allowed m d L 0) (base m L+if pass m d L=0 then 1 else 0) := by
  have h := held (z:=0) (three big) d L
  simpa only [Nat.le_zero,Nat.zero_sub,mul_zero,zero_add] using h

theorem arithmetic (L : ℕ) (size : L=14) :
    number 3=4782969 ∧ entries L=1073676289 ∧
    scale 3 L=18 ∧ E 3 L=54 ∧ N 3 L=18014398509481984 ∧ Q 3 L=225 ∧
    base 3 L=4053239664633446400 ∧ target 3 L 0=4053239663557278376 := by
  subst L
  have eq : scale 3 14=18 := by
    have lo : 17<scale 3 14 := (Nat.lt_clog_iff_pow_lt (by decide : 1<8)).mpr
      (by unfold request number entries;decide)
    have hi : scale 3 14≤18 := (Nat.clog_le_iff_le_pow (by decide : 1<8)).mpr
      (by unfold request number entries;decide)
    omega
  simp only [base,target,N,Q,E,eq,number,entries]
  decide

theorem conditional (d L : ℕ) (size : L=14)
    (finiteCheck : Relabel.Screen (m:=3) (by decide) d L) :
    IsLeast {p | Pay (Single.object 3 d L) 24 p} 480 ∧
    IsLeast {r | Width (Single.populationTensor 3 d L) r} 14348924 ∧
    IsLeast {p | Pay (Single.populationTensor 3 d L) 128 p} 1836662272 ∧
    (Residue.fixed (run 3 d L)).total (Q 3 L)=4053239664633446400 ∧
    IsLeast (allowed 3 d L 0) 4053239664633446401 := by
  obtain ⟨_,a,b,c,t⟩ := Relabel.ternary finiteCheck size.ge
  have h := (arithmetic L size).2.2.2.2.2.2.1
  unfold rise at t
  rw [h] at t
  exact ⟨a,b,c,(ordinary _ _ _).2.1.trans h,t⟩

end
end VerifierLift.Raw
