import VLSignalPay

/-!
Price classification using a single, externally fixed integer input.
The lower bound needs only a joint lift of its class. Upper bounds
work on the indicated representative itself. Zeroing either of the
two total errors raises the positive price from 64q+1 to 64q+2.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {q c : ℕ} {u : Book 6} {t : Run 6}

def tied (v : Book 6) := v.first.G+v.second.G=0 ∨ v.first.L+v.second.L=0

theorem expensive (hq : 7≤q) (a : Accurate u q) (sig : Common q u)
    (h : tied u) : q*64+2≤u.total q := by
  rcases h with none|none
  · by_cases enough : q*64+2≤u.total q
    · exact enough
    have w := Window.uniform (u.first.L+u.second.L)
      (by positivity : (0:ℝ)<1/2^q) (Window.size 6 hq) a.2
    have nonsingular := Matrix.rank_of_det_ne_zero (abs_pos.mp w.1)
    have eq := Fraction.sum u
    rw [none,add_zero] at eq
    have s : 1-(u.first.L+u.second.L)=paid u.first+paid u.second :=
      sub_eq_iff_eq_add.mpr eq
    rw [s,Fintype.card_fin] at nonsingular
    have r := Determinant.rank_add_le (paid u.first) (paid u.second)
    rw [nonsingular] at r
    have low := Nat.mul_le_mul_left q r
    rw [Nat.mul_add] at low
    have bill := Nat.add_le_add (Fraction.charge u.first q) (Fraction.charge u.second q)
    have small : u.total 0<q := by
      unfold Book.total at *
      change q*64≤_ at low
      omega
    exact sensitive_zero (by omega) a sig (Fraction.exact_sum _ a small)
  · exact sensitive_zero (by omega) a sig none

def extra (locked : Bool) (c : ℕ) := if c=0 then 0 else if locked then 2 else 1
def demand (literal : Bool) (q : ℕ) (v : Book 6) :=
  if literal then holds q v else reduce I q z∈shared q v
def valid (locked literal : Bool) (q : ℕ) (t : Run 6) (v : Book 6) :=
  v.run=t ∧ Accurate v q ∧ demand literal q v ∧ (locked=true → tied v)
def costs (locked literal : Bool) (q : ℕ) (t : Run 6) :=
  {p | ∃ v, valid locked literal q t v ∧ v.total q=p}

theorem weak {literal : Bool} (hit : demand literal q u) :
    reduce I q z ∈ shared q u := by
  cases literal
  · exact hit
  · exact passes hit

theorem strong (literal : Bool) (hit : holds q u) : demand literal q u := by
  cases literal
  · exact passes hit
  · exact hit

theorem absent (eq : DefectBill.change t=delta 0) (locked literal : Bool) (q : ℕ) :
    valid locked literal q t (fixed t) ∧ (fixed t).total q=q*64 := by
  have zero : DefectBill.change t=0 := by simp [eq,delta]
  obtain ⟨r,f,s,l,g,p⟩ := fixed_spec t
  have a : holds q (fixed t) := by
    simp only [holds,l,g,f,s,zero,neg_zero,add_zero]
    have h : send q (0:Square 6) z=0 := by
      change proj I q ((0:Square 6)*ᵥ emb I z)=0
      rw [Matrix.zero_mulVec,map_zero]
    exact ⟨h,h⟩
  exact ⟨⟨r,(p q).1,strong _ a,fun _ => Or.inr (by rw [l,g,zero_add])⟩,(p q).2.2.2.1⟩

theorem bound (locked literal : Bool) (eq : DefectBill.change t=delta c)
    (hq : 7≤q) (small : 2*c<2^q) (ok : valid locked literal q t u) :
    q*64+extra locked c≤u.total q := by
  by_cases z : c=0
  · rw [extra,ite_eq_left z,add_zero]
    exact Window.total u hq ok.2.1
  have same : DefectBill.change u.run=delta c := by rw [ok.1,eq]
  have h := intersection same (weak ok.2.2.1) (Nat.pos_of_ne_zero z) small
  rw [extra,ite_eq_right z]
  cases locked
  · exact sensitive hq ok.2.1 h
  · exact expensive hq ok.2.1 h (ok.2.2.2 rfl)

theorem optimum (locked literal : Bool) (eq : DefectBill.change t=delta c)
    (hq : 7≤q) (small : 2*c<2^q) :
    IsLeast (costs locked literal q t) (q*64+extra locked c) := by
  have limit := fun v => bound (u:=v) locked literal eq hq small
  refine ⟨?_,?_⟩
  · suffices ∃ v, valid locked literal q t v ∧ v.total q≤q*64+extra locked c by
      obtain ⟨v,h,b⟩ := this
      exact ⟨v,h,le_antisymm b (limit v h)⟩
    by_cases p : c=0
    · subst c
      have x := absent eq locked literal q
      exact ⟨_,x.1,x.2.le⟩
    rw [extra,ite_eq_right p]
    cases locked
    · obtain ⟨v,r,ok,s,_,_,a⟩ := upper eq (by omega : 1≤q)
      exact ⟨v,⟨r,ok,strong _ s,by simp⟩,a⟩
    · obtain ⟨v,r,ok,s,g,_,a⟩ := upper_zero eq q
      exact ⟨v,⟨r,ok,strong _ s,fun _ => Or.inl g⟩,a⟩
  · rintro _ ⟨v,h,rfl⟩;exact limit v h

end
end VerifierLift.Signal
