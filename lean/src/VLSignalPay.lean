import VLSignalPieces

/-! Two explicit settlements on the same test input. One uses only
a zero sum. The sharper price uses both permitted types of error.
Both evaluate the exact public vector z, without changing its lift. -/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Residue Fraction Matrix
variable {q c : ℕ} {u : Book 6} {t : Run 6}

def holds (q : ℕ) (u : Book 6) :=
  send q (u.first.G+u.first.L) z=0 ∧ send q (u.second.G+u.second.L) z=0

theorem passes (h : holds q u) : reduce I q z∈shared q u := by
  rw [exact_alignment]
  exact ⟨z,h,rfl⟩

theorem test {A B : Square 6} (a : paid u.first=A) (b : paid u.second=B)
    (eq : DefectBill.change u.run=delta c)
    (combined : proj I q ((1-(A+B)) *ᵥ emb I z)=0)
    (back : proj I q ((delta c-B) *ᵥ emb I z)=0) : holds q u := by
  have h : send q (delta c-B) z=0 := back
  have g : send q (1-(A+B)) z=0 := combined
  rw [holds,← relation,← relation,a,b,DefectBill.first_eq]
  change send q (1-DefectBill.change u.run-A) z=0 ∧
    send q (DefectBill.change u.run-B) z=0
  rw [eq,show 1-delta c-A=1-(A+B)-(delta c-B) by abel,
    sub_send,LinearMap.sub_apply,g,h,sub_zero]
  exact ⟨rfl,rfl⟩

def X₀ (c : ℕ) := old+correction c w
def Y₀ (c : ℕ) : Square 6 := vecMulVec w (direction c)
def X (q c : ℕ) := core+correction c (tilt q)
def Y (q c : ℕ) : Square 6 := vecMulVec (tilt q) (direction c+tiny q • e 3)
def G (q : ℕ) : Square 6 := -(2:ℝ)^q • edge 3 0
def L (q : ℕ) : Square 6 := -tiny q • vecMulVec w (e 3)

theorem locked_sum (c : ℕ) : X₀ c+Y₀ c=1 := by
  ext i j
  simp only [X₀,Y₀,old,correction,direction,edge,vecMulVec_apply,
    Matrix.add_apply,Matrix.sub_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem sum (q c : ℕ) : X q c+Y q c+G q+L q=1 := by
  ext i j
  simp only [X,Y,G,L,core,old,correction,direction,tilt,edge,vecMulVec_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  have a : (2:ℝ)^q*tiny q*(e (3:I) i*e (3:I) j)=1*(e (3:I) i*e (3:I) j) := by
    rw [cancel]
  linarith only [a]

theorem divisible (q : ℕ) : Determinant.Divisible q (G q) := by
  have a : Clear 0 (edge 3 0:Square 6) := dyad (integer _) (integer _)
  intro i j
  obtain ⟨v,h⟩ := a i j
  rw [pow_zero,one_mul] at h
  exact ⟨-v,by rw [G,Matrix.smul_apply,smul_eq_mul,h,Int.cast_neg,neg_mul,mul_neg]⟩

theorem small (q : ℕ) (i j : I) : |L q i j|≤1/2^q := by
  rw [L,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,abs_mul,abs_neg,
    abs_of_pos (by unfold tiny;positivity : 0<tiny q)]
  apply mul_le_of_le_one_right (by unfold tiny;positivity)
  simp only [w,Pi.sub_apply,Fraction.e]
  split_ifs <;> norm_num

theorem signal (q c : ℕ) : proj I q ((delta c-Y q c) *ᵥ emb I z)=0 := by
  rw [sub_mulVec,hit,Y,Fraction.outer,add_dotProduct,read,smul_dotProduct,
    (Raw.eval _ _).1,coordinates.2.2.2,smul_zero,add_zero,tilt,smul_add,smul_smul,
    show ∀ a b : Vec 6, a-(a+b) = -b from fun a b => by abel]
  rw [map_neg,mul_comm (2*(c:ℝ)) ((2:ℝ)^q),project (integer 3)
    ⟨2*(c:ℤ),by simp⟩,neg_zero]

theorem all_signal (q c : ℕ) : proj I q ((1-(X q c+Y q c)) *ᵥ emb I z)=0 := by
  have eq : 1-(X q c+Y q c)=G q+L q := by rw [← sum q c];abel
  rw [eq,add_mulVec,L,smul_mulVec,Fraction.outer,(Raw.eval _ _).1,
    coordinates.2.2.2,zero_smul,smul_zero,add_zero]
  change send q (G q) z=0
  rw [(big (divisible q)).2,LinearMap.zero_apply]

theorem upper_zero (eq : DefectBill.change t=delta c) (q : ℕ) :
    ∃ u : Book 6, u.run=t ∧ Accurate u q ∧ holds q u ∧
    u.first.G+u.second.G=0 ∧ u.first.L+u.second.L=0 ∧ u.total q≤q*64+2 := by
  have a : quote q (X₀ c) (q*62+(q+1)) := (old_price q).add (charge whole q c)
  have b : quote q (Y₀ c) (q+1) := by
    simpa only [Nat.zero_add,Y₀] using cost_one whole (direction_height c) q
  obtain ⟨u,r,x,y,g,h,ok,p⟩ := honest (G:=0) (L:=0) a b t
    (by rw [locked_sum,add_zero,add_zero]) (fun _ _ => ⟨0,by simp⟩)
    (by intro i j;rw [Matrix.zero_apply,abs_zero];positivity)
  refine ⟨u,r,ok,test x y (by rw [r,eq]) ?_ ?_,g,h,by omega⟩
  · rw [locked_sum,sub_self,zero_mulVec,map_zero]
  · rw [sub_mulVec,hit,Y₀,Fraction.outer,read,sub_self,map_zero]

theorem upper (eq : DefectBill.change t=delta c) (pos : 1≤q) :
    ∃ u : Book 6, u.run=t ∧ Accurate u q ∧ holds q u ∧
      u.first.G+u.second.G=G q ∧ u.first.L+u.second.L=L q ∧ u.total q≤q*64+1 := by
  have a : quote q (X q c) (q*61+(q+1)) :=
    (core_price q).add (charge (tilt_height q) _ _)
  have b : quote q (Y q c) (q+q) := by
    have y : height q (direction c+tiny q • e (3:I)) :=
      ((direction_height c).raise pos).add ((integer 3).divide q)
    simpa only [Nat.zero_add,Y] using cost_one (tilt_height q) y q
  obtain ⟨u,r,x,y,g,h,ok,p⟩ := honest a b t (sum q c) (divisible q) (small q)
  exact ⟨u,r,ok,test x y (by rw [r,eq]) (all_signal q c) (signal q c),g,h,by omega⟩

end
end VerifierLift.Signal
