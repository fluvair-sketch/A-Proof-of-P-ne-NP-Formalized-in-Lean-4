import VLFractionMake

/-! Assemble the two bills with an explicit nonzero aggregate
integer multiple if necessary. A height-a vector may be used on
either side of a rank-one term. -/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay Residue
variable {E a b q p r : ℕ} {A B G L : Square E} {x y : Slot E → ℝ}

theorem honest (m : quote q A p) (k : quote q B r) (t : Run E)
    (eq : A+B+G+L=1) (big : Determinant.Divisible q G) (tiny : ∀ i j, |L i j|≤1/2^q) :
    ∃ u : Book E, u.run=t ∧ paid u.first=A ∧ paid u.second=B ∧
      u.first.G+u.second.G=G ∧ u.first.L+u.second.L=L ∧ Accurate u q ∧ u.total q≤p+r := by
  obtain ⟨n,f,e,l⟩ := m
  obtain ⟨b,g,a,d,c⟩ := k.bill (t.Zhat-t.F)
  let first : Replay.Bill (E:=E) (t.Z-t.Zhat) :=
    ⟨n,f,G,t.Z-t.Zhat-A-G,by rw [e];abel⟩
  have g' : first.G+b.G=G := by rw [a,add_zero]
  have l' : first.L+b.L=L := by
    change t.Z-t.Zhat-A-G+b.L=L
    rw [d]
    have all := (diagonal t).trans eq.symm
    calc
        _ = (t.Z-t.Zhat+(t.Zhat-t.F))-(B+A+G) := by abel
        _ = _ := by rw [all];abel
  refine ⟨⟨t,first,b⟩,rfl,e,g,g',l',⟨?_,?_⟩,Nat.add_le_add l c⟩
  · exact g'.symm ▸ big
  · exact l'.symm ▸ tiny

theorem height.add (hx : height a x) (hy : height a y) : height a (x+y) := by
  intro i
  obtain ⟨m,u⟩ := hx i
  obtain ⟨n,v⟩ := hy i
  exact ⟨m+n,by rw [Pi.add_apply,mul_add,u,v,Int.cast_add]⟩

theorem height.sub (hx : height a x) (hy : height a y) : height a (x-y) := by
  intro i
  obtain ⟨m,u⟩ := hx i
  obtain ⟨n,v⟩ := hy i
  exact ⟨m-n,by rw [Pi.sub_apply,mul_sub,u,v,Int.cast_sub]⟩

theorem height.scale (hx : height a x) (c : ℤ) : height a ((c:ℝ) • x) := by
  intro i
  obtain ⟨m,u⟩ := hx i
  exact ⟨c*m,by rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul,← u];ring⟩

theorem height.power (hx : height a x) (k : ℕ) : height a ((2:ℝ)^k • x) :=
  by simpa using hx.scale ((2:ℤ)^k)

theorem height.raise (h : a≤b) (hx : height a x) : height b x := by
  intro i
  obtain ⟨m,e⟩ := hx i
  exact ⟨(2:ℤ)^(b-a)*m,by
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← e,← mul_assoc,← pow_add,Nat.sub_add_cancel h]⟩

def tiny (a : ℕ) : ℝ := 1/2^a

theorem cancel (a : ℕ) : (2:ℝ)^a*tiny a=1 := by
  rw [tiny,mul_one_div,div_self (by positivity)]

theorem height.divide (hx : height 0 x) (a : ℕ) : height a (tiny a • x) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,cancel,one_mul]
  simpa only [pow_zero,one_mul] using hx i

theorem height.int (hx : height 0 x) : ∃ z : Z (Slot E), emb _ z=x := by
  choose m hm using hx
  exact ⟨m,funext fun i => by change (m i:ℝ)=x i;simpa using (hm i).symm⟩

theorem multiple (hx : height 0 x) (q : ℕ) :
    proj (Slot E) q ((2:ℝ)^q • x)=0 := by
  obtain ⟨z,rfl⟩ := hx.int
  apply mod0.mpr
  refine ⟨z,?_⟩
  funext i;simp [nsmul_eq_mul]

theorem project (hx : height 0 x) {c : ℝ} (hz : ∃ w : ℤ, c=w) (q : ℕ) :
    proj (Slot E) q (((2:ℝ)^q*c) • x)=0 := by
  obtain ⟨a,rfl⟩ := hz
  rw [mul_smul]
  exact multiple (hx.scale a) q

theorem coefficient (hx : height 0 x) (z : Z (Slot E)) :
    ∃ w : ℤ, dotProduct x (emb _ z)=(w:ℝ) := by
  obtain ⟨u,rfl⟩ := hx.int
  exact ⟨∑ i, u i*z i,by simp only [dotProduct,Int.cast_sum,Int.cast_mul];rfl⟩

end
end VerifierLift.Fraction
