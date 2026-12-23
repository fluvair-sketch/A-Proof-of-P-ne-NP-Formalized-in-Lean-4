import VLSignalSlices

/-!
The one-vector signal is exact even at the precision boundary.
At fixed q it detects 2c modulo Q, not positivity of c alone.
There is no wraparound in the bounded boxes with the chosen q.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {q c : ℕ} {u : Book 6} {t : Run 6}

theorem residue (q c : ℕ) : (2*c%(2^q:ℕ)) • token q = (2*c) • token q := by
  calc
    _ = (2*c%(2^q:ℕ)) • token q + (2*c/(2^q:ℕ)) • ((2^q:ℕ) • token q) := by
        rw [token,period,smul_zero,add_zero]
    _ = _ := by
        rw [← mul_smul,← add_smul,mul_comm (2*c/2^q) (2^q),Nat.mod_add_div]

theorem alive (hq : 7≤q) (eq : DefectBill.change u.run=delta c)
    (h : reduce I q z∈shared q u) (ne : ¬(2:ℕ)^q ∣ 2*c) : Common q u := by
  unfold shared at h
  rw [eq] at h
  obtain ⟨a,b⟩ := on_clean (integral c) _ _ _ h
  rw [on_input,apply_delta] at a b
  rw [← residue] at b
  have pos : 0<2*c%2^q := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ne)
  have p : 0<q := by omega
  refine ⟨_,order p,?_,half _ (period _ _) b pos (Nat.mod_lt _ (by positivity))⟩
  have x := (image q (paid u.first)).nsmul_mem a (2^(q-1))
  rwa [midpoint p] at x

theorem wrap (eq : DefectBill.change t=delta c)
    (van : (2:ℕ)^q∣2*c) (locked literal : Bool) :
    valid locked literal q t (fixed t) := by
  obtain ⟨r,f,s,l,g,p⟩ := fixed_spec t
  have b : send q (DefectBill.change t) z=0 := by
    rw [eq,apply_delta]
    obtain ⟨d,h⟩ := van
    rw [h,mul_comm,mul_smul,token,period,smul_zero]
  have a : send q (-DefectBill.change t) z=0 := by
    rw [← zero_sub,sub_send,LinearMap.sub_apply,b,sub_zero]
    change proj I q ((0:Square 6) *ᵥ emb I z)=0
    rw [Matrix.zero_mulVec,map_zero]
  have hit : holds q (fixed t) := by
    rw [holds,f,l,s,g,add_zero,add_zero];exact ⟨a,b⟩
  exact ⟨r,(p q).1,strong _ hit,fun _ => Or.inr (by rw [l,g,add_zero])⟩

theorem periodic (eq : DefectBill.change t=delta c) (hq : 7≤q) (locked literal : Bool) :
    IsLeast (costs locked literal q t) (q*64+
      if (2:ℕ)^q∣2*c then 0 else if locked then 2 else 1) := by
  by_cases d : (2:ℕ)^q∣2*c
  · rw [ite_eq_left d,add_zero]
    refine ⟨⟨fixed t,wrap eq d _ _,((fixed_spec t).2.2.2.2.2 q).2.2.2.1⟩,?_⟩
    rintro p ⟨v,h,rfl⟩
    exact Window.total v hq h.2.1
  rw [ite_eq_right d]
  have lb (v : Book 6) (ok : valid locked literal q t v) :
      q*64+(if locked then 2 else 1)≤v.total q := by
    have h := alive (u:=v) hq (by rw [ok.1,eq]) (weak ok.2.2.1) d
    cases locked
    · exact sensitive hq ok.2.1 h
    · exact expensive hq ok.2.1 h (ok.2.2.2 rfl)
  refine ⟨?_,?_⟩
  · suffices ∃ v, valid locked literal q t v ∧ v.total q≤q*64+(if locked then 2 else 1) by
      obtain ⟨v,p,h⟩ := this
      exact ⟨v,p,le_antisymm h (lb _ p)⟩
    cases locked
    · obtain ⟨v,r,ok,h,_,_,p⟩ := upper eq (show 1≤q by omega)
      exact ⟨v,⟨r,ok,strong _ h,by simp⟩,p⟩
    · obtain ⟨v,r,ok,h,_,l,p⟩ := upper_zero eq q
      exact ⟨v,⟨r,ok,strong _ h,fun _ => Or.inr l⟩,p⟩
  · rintro _ ⟨v,h,rfl⟩;exact lb _ h

theorem boundary (q : ℕ) (ok : 7≤q) (v : Run 6)
    (eq : DefectBill.change v=delta (2^(q-1))) :
    IsLeast (costs false true q v) (q*64) := by
  have e : 2^q∣2*2^(q-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h := periodic eq ok false true
  rwa [ite_eq_left e,add_zero] at h

end
end VerifierLift.Signal
