import VLSignalIntersection

/-!
The same public vector z=(1,3,2,0,...) works on every input. If c
literal transpositions are added to the history, the displacement on
z is 2c times w=(1,-1,0,...). These predicted values force a common
nonzero residue whenever 0 < 2c < Q.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Residue Fraction Matrix
variable {q c : ℕ}

abbrev I := Slot 6
def wZ : Z I := fun i => if i=0 then 1 else if i=1 then -1 else 0
def aux : Z I := fun i => if i=1 then 2 else if i=2 then 1 else 0
def z : Z I := wZ + (2:ℕ) • aux
def w : Vec 6 := e 0-e 1
def delta (c : ℕ) : Square 6 := -(c:ℝ) • vecMulVec w w
def token (q : ℕ) := reduce I q wZ

theorem wz : emb I wZ=w := by
  funext i
  change (wZ i:ℝ)=_
  by_cases a : i=0
  · subst i;norm_num [wZ,w,e]
  by_cases b : i=1
  · subst i;norm_num [wZ,w,e]
  · simp [wZ,w,e,a,b,Ne.symm a,Ne.symm b]

theorem coordinates : emb I z 0=1 ∧ emb I z 1=3 ∧ emb I z 2=2 ∧ emb I z 3=0 := by
  simp [emb,z,wZ,aux,nsmul_eq_mul]

theorem hit (c : ℕ) : delta c *ᵥ emb I z= (2*(c:ℝ)) • w := by
  have e : w ⬝ᵥ emb I z=(-2:ℝ) := by
    rw [w,sub_dotProduct,(Raw.eval _ _).1,(Raw.eval _ _).1,coordinates.1,coordinates.2.1]
    norm_num
  rw [delta,smul_mulVec,Fraction.outer,e,smul_smul]
  congr 1;ring

theorem integral (c : ℕ) : Clear 0 (delta c) := by
  have t : height 0 w := (integer _).sub (integer _)
  have r : Clear 0 (vecMulVec w w) := dyad t t
  intro i j
  obtain ⟨v,h⟩ := r i j
  rw [pow_zero,one_mul] at h
  exact ⟨-(c:ℤ)*v,by rw [pow_zero,one_mul,delta,Matrix.smul_apply,smul_eq_mul,h,
    Int.cast_mul,Int.cast_neg,Int.cast_natCast]⟩

theorem period (q : ℕ) (x : Z I) : (2^q:ℕ) • reduce I q x=0 := by
  rw [← map_nsmul,unit0];exact ⟨x,rfl⟩

theorem order (hq : 0<q) : (2^(q-1):ℕ) • token q≠0 := by
  intro h
  rw [token,← map_nsmul,unit0] at h
  obtain ⟨x,e⟩ := h
  have g : (2^q:ℕ) • x 0 = (2^(q-1):ℕ) • wZ 0 := congrFun e 0
  rw [nsmul_eq_mul,nsmul_eq_mul,show wZ 0=1 by rfl,mul_one] at g
  have p : (0:ℤ)<↑((2^(q-1)):ℕ) := by positivity
  have nz : (0:ℤ)<x 0 :=
    pos_of_mul_pos_right (g.symm ▸ p) (by positivity : (0:ℤ)≤↑((2^q):ℕ))
  have le : (↑((2^q):ℕ):ℤ)≤↑((2^(q-1)):ℕ) := by
    exact (le_mul_of_one_le_right (by positivity) (show (1:ℤ)≤x 0 by omega)).trans_eq g
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) (show q-1<q by omega)))
    (by exact_mod_cast le)

theorem apply_delta (q c : ℕ) :
    send q (delta c) z=(2*c) • token q := by
  change proj I q (delta c *ᵥ emb I z)=(2*c) • proj I q (emb I wZ)
  rw [hit,wz,← map_nsmul]
  congr 1
  funext i
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,smul_eq_mul]

theorem midpoint (hq : 0<q) (c : ℕ) :
    (2^(q-1):ℕ) • (reduce I q z-(2*c) • token q)=(2^(q-1):ℕ) • token q := by
  have p : (2^(q-1):ℕ)*2=2^q := by rw [← pow_succ,Nat.sub_add_cancel hq]
  rw [z,map_add,map_nsmul,smul_sub,smul_add,← mul_smul,← mul_smul,p,
    ← mul_assoc,p,mul_comm (2^q:ℕ) c,mul_smul,token,period,period,smul_zero,add_zero,sub_zero]

theorem intersection {u : Book 6} (eq : DefectBill.change u.run=delta c)
    (h : reduce I q z∈shared q u) (pos : 0<c) (lt : 2*c<2^q) : Common q u := by
  have qpos : 0<q := by by_contra! n;rw [Nat.eq_zero_of_le_zero n,pow_zero] at lt;omega
  unfold shared at h
  rw [eq] at h
  obtain ⟨a,b⟩ := on_clean (integral c) _ _ _ h
  rw [on_input,apply_delta] at a b
  refine ⟨_,order qpos,?_,half _ (period _ _) b (by omega) lt⟩
  have x := (image q (paid u.first)).nsmul_mem a (2^(q-1))
  rwa [midpoint qpos] at x

end
end VerifierLift.Signal
