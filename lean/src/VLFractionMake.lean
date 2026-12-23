import VLFractionBound

/-!
Explicit assembly of dyadic bills. A quoted payment always has real
rectangular factors in the original Replay.Piece type. No restriction
is placed on the errors of an individual bill.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay Residue
variable {E q p r a b : ℕ} {A B : Square E}

def quote (q : ℕ) (A : Square E) (p : ℕ) :=
  ∃ n : ℕ, ∃ f : Fin n → Replay.Piece E,
    (∑ i, (f i).matrix)=A ∧ (∑ i,(q+(f i).height)*(f i).width)≤p

theorem exact_quote (c : Clear a A) (l : A.rank≤r) (q : ℕ) :
    quote q A ((q+a)*r) := by
  obtain ⟨L,R,h⟩ := Books.factors A
  let z : Replay.Piece E := ⟨A.rank,a,L,R,by rw [h];exact c⟩
  exact ⟨1,fun _ => z,by rw [Fin.sum_univ_one];exact h,by
    rw [Fin.sum_univ_one];exact Nat.mul_le_mul_left _ l⟩

theorem quote.add (x : quote q A p) (y : quote q B r) : quote q (A+B) (p+r) := by
  obtain ⟨a,f,s,u⟩ := x
  obtain ⟨b,g,t,v⟩ := y
  let h := Sum.elim f g
  let e := finSumFinEquiv (m:=a) (n:=b)
  refine ⟨a+b,h ∘ e.symm,?_,?_⟩
  · have w := Equiv.sum_comp e.symm (fun i => (h i).matrix)
    rw [Fintype.sum_sum_type] at w
    exact w.trans (congrArg₂ (·+·) s t)
  · have w := Equiv.sum_comp e.symm (fun i => (q+(h i).height)*(h i).width)
    rw [Fintype.sum_sum_type] at w
    exact w.trans_le (Nat.add_le_add u v)

theorem quote.mono (x : quote q A p) (le : p≤r) : quote q A r := by
  obtain ⟨a,f,s,u⟩ := x;exact ⟨a,f,s,u.trans le⟩

theorem quote.bill (x : quote q A p) (T : Square E) :
    ∃ v : Replay.Bill T, paid v=A ∧ v.G=0 ∧ v.L=T-A ∧ v.price q≤p := by
  obtain ⟨a,f,s,u⟩ := x
  exact ⟨⟨a,f,0,T-A,by rw [s];abel⟩,s,rfl,rfl,u⟩

theorem book (x : quote q A p) (y : quote q B r) (t : Run E)
    (tiny : ∀ i j, |(1-(A+B)) i j|≤1/2^q) :
    ∃ u : Book E, u.run=t ∧ paid u.first=A ∧ paid u.second=B ∧
      u.first.L+u.second.L=1-(A+B) ∧ Accurate u q ∧ u.total q≤p+r := by
  obtain ⟨l,el,g,h,p₁⟩ := x.bill (t.Z-t.Zhat)
  obtain ⟨k,ek,d,c,p₂⟩ := y.bill (t.Zhat-t.F)
  have eq : l.L+k.L=1-(A+B) := by
    rw [h,c,← diagonal t];abel
  refine ⟨⟨t,l,k⟩,rfl,el,ek,eq,⟨?_,?_⟩,Nat.add_le_add p₁ p₂⟩
  · change Determinant.Divisible q (l.G+k.G)
    intro i j;exact ⟨0,by rw [g,d,zero_add,Matrix.zero_apply,Int.cast_zero,mul_zero]⟩
  · exact eq.symm ▸ tiny

def height (a : ℕ) (x : Slot E → ℝ) := ∀ i, ∃ z : ℤ, (2:ℝ)^a*x i=(z:ℝ)

theorem unit (x : Slot E → ℝ) (h : ∀ i, ∃ z : ℤ, x i=(z:ℝ)) : height 0 x :=
  fun i => by simpa only [pow_zero,one_mul] using h i

theorem dyad {x y : Slot E → ℝ} (l : height a x) (r : height b y) :
    Clear (a+b) (Matrix.vecMulVec x y) := by
  intro i j
  obtain ⟨u,h⟩ := l i
  obtain ⟨v,g⟩ := r j
  exact ⟨u*v,by rw [Matrix.vecMulVec_apply,Int.cast_mul,← h,← g,pow_add];ring⟩

theorem cost_one {x y : Slot E → ℝ} (l : height a x) (r : height b y) (q : ℕ) :
    quote q (Matrix.vecMulVec x y) (q+(a+b)) := by
  simpa only [mul_one] using exact_quote (dyad l r) (Matrix.rank_vecMulVec_le _ _) q

def e (i : Slot E) : Slot E → ℝ := fun j => if i=j then 1 else 0
def edge (i j : Slot E) := Matrix.vecMulVec (e i) (e j)

theorem integer (i : Slot E) : height 0 (e i) := by
  apply unit
  intro j
  rw [e];split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem one_edge (q : ℕ) (i j : Slot E) : quote q (edge i j) q :=
  cost_one (integer i) (integer j) q

theorem move (i j : Slot E) (x : Z (Slot E)) (k : Slot E) :
    act (edge i j) x k=e i k * x j := by
  rw [apply_act,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [edge,Matrix.vecMulVec_apply,e]
  · intro t _ ne;simp [edge,Matrix.vecMulVec_apply,e,Ne.symm ne]

theorem original (D : Square E) : DefectBill.change (Books.history D)=D := by
  rw [DefectBill.change,Books.run_zero,Books.run_fast,sub_zero]

end
end VerifierLift.Fraction
