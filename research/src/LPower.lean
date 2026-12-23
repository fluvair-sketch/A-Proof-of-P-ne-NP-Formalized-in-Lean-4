import LTrace

/-! The two independent integer parameters are m (extra refusals)
and r (depth of the external connector). They are never identified. -/
namespace KnotRoundTrip.Next.JointLink
open Matrix
noncomputable section
variable {R : Type} [CommRing R]

def seq (z : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | m+2 => (z+2)*seq z (m+1)-seq z m

def seed (z : R) : ℕ → R
  | 0 => -(z^2*(z+3))
  | r+1 => seed z r*(seed z r-z*(z+4))

def polynomial (z : R) (m r : ℕ) := z+4+(seq z m)^2*seed z r

def motor (x y : Mat R) : ℕ → Mat R
  | 0 => y
  | r+1 => bracket x (motor x y r)
def joint (x y : Mat R) (m r : ℕ) := bracket (x^m) (motor x y r)

variable {x y : Mat R}

theorem step (h : det x=1) (m : ℕ) :
    x^(m+2)=trace x • (x^(m+1))-x^m := by
  rw [pow_add,pow_two,cayley x h,mul_sub,mul_smul_comm,mul_one,pow_succ]

theorem power (h : det x=1) (m : ℕ) (y : Mat R) :
    lie (x^m) y=seq (trace x-2) m • lie x y := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lie,seq]
  | one => simp [seq]
  | more m ih jh =>
    have a : lie (x^(m+2)) y = trace x • lie (x^(m+1)) y-lie (x^m) y := by
      rw [step h]
      unfold lie
      rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_sub]
      abel
    rw [a,ih,jh,seq,sub_add_cancel,smul_smul,← sub_smul]

theorem stretch (h : det x=1) (k : det y=1) (m : ℕ) :
    deficit (x^m) y=seq (trace x-2) m ^2*deficit x y := by
  have d : det (x^m)=1 := by rw [det_pow,h,one_pow]
  rw [determinant _ _ d k,power h,det_smul,determinant _ _ h k,Fintype.card_fin,mul_neg]

theorem safe (h : det x=1) (k : det y=1) (r : ℕ) : det (motor x y r)=1 := by
  induction r with
  | zero => exact k
  | succ r ih => exact closed h ih

theorem base (h : det x=1) (k : det y=1)
    (l : trace y=trace x) (j : trace (x*y)=trace x) (r : ℕ) :
    deficit x (motor x y r)=seed (trace x-2) r := by
  induction r with
  | zero =>
    rw [motor,fricke x y h k,j,l,seed];ring
  | succ r ih =>
    rw [motor,recur x _ h (safe h k r),ih,seed];ring

theorem master (h : det x=1) (k : det y=1)
    (l : trace y=trace x) (j : trace (x*y)=trace x) (m r : ℕ) :
    trace x+trace (joint x y m r)=polynomial (trace x-2) m r := by
  have u := stretch h (safe h k r) m
  rw [base h k l j] at u
  rw [joint,polynomial,← u,deficit];ring

theorem mapped {S : Type} [CommRing S] (f : R →+* S) (z : R) (m r : ℕ) :
    f (polynomial z m r)=polynomial (f z) m r := by
  have a : f (seq z m)=seq (f z) m := by
    induction m using Nat.twoStepInduction with
    | zero => simp [seq]
    | one => simp [seq]
    | more m ih jh => rw [seq,seq,map_sub,map_mul,map_add,map_ofNat,ih,jh]
  have b : f (seed z r)=seed (f z) r := by
    induction r with
    | zero => simp [seed,map_ofNat]
    | succ r ih => simp only [seed,map_mul,map_sub,map_add,map_ofNat,ih]
  simp only [polynomial,map_add,map_mul,map_pow,map_ofNat,a,b]

end
end KnotRoundTrip.Next.JointLink
