import VLDuoMatch

/-!
Exact cost for the prescribed vector in the two active slots. It is
the same whether the indicated representative is required or an
arbitrary simultaneous integer lift is accepted.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open PNP Replay Matrix Fraction
open Signal (I w delta)
variable {r : Run 6} {q c t : ℕ} {u : Book 6}

def valid (lock literal : Bool) (q : ℕ) (x : Residue.Z I) (r : Run 6) (u : Book 6) :=
  u.run=r ∧ Accurate u q ∧
  (if literal then agrees x q u else Residue.reduce I q x∈Residue.shared q u) ∧
  (lock=true → Signal.tied u)

def costs (lock literal : Bool) (q : ℕ) (x : Residue.Z I) (r : Run 6) :=
  {p | ∃ u : Book 6, valid lock literal q x r u ∧ u.total q=p}

def price (lock : Bool) (q t d : ℕ) := q*64+
  (if lock then min q (2*depth q t d) else depth q t d)

theorem cap (eq : DefectBill.change r=delta c) (q : ℕ) (x : Residue.Z I) :
    ∃ v : Book 6, v.run=r ∧ Accurate v q ∧ agrees x q v ∧
      v.first.G+v.second.G=0 ∧ v.first.L+v.second.L=0 ∧ v.total q≤q*64+q := by
  have rank : (delta c).rank≤1 := by
    have y : delta c=vecMulVec (-(c:ℝ) • w) w := by
      ext i j
      simp only [delta,vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [y]
    exact rank_vecMulVec_le _ _
  have a : quote q (1-delta c) (q*64) :=
    exact_quote (r:=64) (Residue.unit_clear.minus (Signal.integral c)) (rank_le_card_width _) q
  have b : quote q (delta c) q := by
    simpa only [add_zero,mul_one] using exact_quote (Signal.integral c) rank q
  obtain ⟨v,h,lo,hi,g,l,z,p⟩ := honest (G:=0) (L:=0) a b r
    (by rw [sub_add_cancel,add_zero,add_zero]) (fun _ _ => ⟨0,by simp⟩)
    (by intro i j;rw [Matrix.zero_apply,abs_zero];positivity)
  refine ⟨v,h,z,at_point lo hi (by rw [h,eq]) ?_ rfl,g,l,p⟩
  rw [sub_add_cancel,sub_self,zero_mulVec,map_zero]

theorem lower (eq : DefectBill.change r=delta c) (hq : 7≤q)
    {lock literal : Bool} (v : valid lock literal q (point t) r u) :
    price lock q t (c*t)≤u.total q := by
  have keep : Residue.reduce I q (point t)∈Residue.shared q u := by
    cases literal
    · exact v.2.2.1
    · exact weak v.2.2.1
  have same : DefectBill.change u.run=delta c := by rw [v.1,eq]
  have count := mass same keep
  cases lock
  · exact unrestricted hq v.2.1 count
  · exact locked hq v.2.1 count (v.2.2.2 rfl)

theorem on_test {x : Residue.Z I} (literal : Bool) (y : agrees x q u) :
    if literal then agrees x q u else Residue.reduce I q x∈Residue.shared q u := by
  cases literal
  · exact weak y
  · exact y

theorem exact_price (eq : DefectBill.change r=delta c) (hq : 7≤q)
    (t : ℕ) (lock literal : Bool) :
    IsLeast (costs lock literal q (point t) r) (price lock q t (c*t)) := by
  have lb (u : Book 6) := lower (u:=u) (t:=t) (lock:=lock) (literal:=literal) eq hq
  refine ⟨?_,?_⟩
  · suffices ∃ v, valid lock literal q (point t) r v ∧ v.total q≤price lock q t (c*t) by
      obtain ⟨v,a,b⟩ := this
      exact ⟨v,a,le_antisymm b (lb _ a)⟩
    obtain ⟨p⟩ := build q t (c*t)
    cases lock with
    | false =>
      obtain ⟨v,a,b,h,l⟩ := p.paid_free eq (le _ _ _)
      exact ⟨v,⟨a,b,on_test literal h,by simp⟩,l⟩
    | true =>
      rw [price,ite_eq_left rfl]
      rcases le_total q (2*depth q t (c*t)) with e|e
      · obtain ⟨v,a,b,h,g,_,l⟩ := cap eq q (point t)
        rw [min_eq_left e]
        exact ⟨v,⟨a,b,on_test literal h,fun _ => Or.inl g⟩,l⟩
      · obtain ⟨v,a,b,h,g,_,l⟩ := p.paid_locked eq
        rw [min_eq_right e]
        exact ⟨v,⟨a,b,on_test literal h,fun _ => Or.inl g⟩,l⟩
  · rintro _ ⟨v,h,rfl⟩;exact lb v h

end
end VerifierLift.Duo
