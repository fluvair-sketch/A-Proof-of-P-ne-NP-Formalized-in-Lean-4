import OwnWindows

/-! Both integer scales from the window analysis, including
the cost of installing the initial head filter. The depth only
depends on the fixed machine, length and window allowance. -/
namespace CoastlineQ.Own.Windows
open Complexity Complexity.TM Complexity.CircuitCode
open Quant
open scoped Classical
noncomputable section

private theorem combine {n g k m v w : ℕ} (clk : w=2*n+3)
    (big : (8192*(6*k+6))^2≤n)
    (c : 8192*g≤Size.width n) (price : 8192*m*v≤Size.width n) :
    2048*(g+k*(w+1)+m*v+n+5)≤Size.width n := by
  have root : 8192*(6*k+6)≤Nat.sqrt n := Nat.le_sqrt'.mpr big
  have pos : 1≤n := by
    have a : 0<(8192*(6*k+6))^2 := by positivity
    omega
  have kn : k≤k*n := Nat.le_mul_of_pos_right _ pos
  have h : 8192*(k*(w+1)+n+5)≤Size.width n := by
    calc
      _ ≤ 8192*(6*k+6)*n := by
        rw [clk,Nat.mul_assoc];ring_nf;omega
      _ = n*(8192*(6*k+6)) := Nat.mul_comm ..
      _ ≤ n*Nat.sqrt n := Nat.mul_le_mul_left _ root
  rw [Nat.mul_assoc] at price
  omega

variable {j : ℕ} (A : TM j)

def small (x : Qualified A) (C : RawCircuit) :=
  candidate (packet A x) C ∧ 8192*C.length≤Size.width (length A x)

theorem bounded (norm : Reset.marked A) (m : ℕ) :
    ∃ L N, 0<L ∧ ∀ n≥N, ∃ H, 1≤H ∧ H<n ∧
      Size.width n*(n.size+1)≤L*H^5 ∧
      ∀ (x : Qualified A), length A x=n →
      ∀ (C : RawCircuit) (W : Finset ℕ), small A x C → W.card≤m →
        covers A x H W C → survives A x H C := by
  obtain ⟨k,F,r⟩ := total A norm
  obtain ⟨L,M,pos,h⟩ := ConeRate.fits (Cone.base j) (machine A) (8192*m)
  refine ⟨L,max (max F M) ((8192*(6*k+6))^2),pos,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨u,v⟩ := max_le_iff.mp a
  obtain ⟨H,one,cap,fee,scale⟩ := h n v
  refine ⟨H,one,cap,scale,?_⟩
  rintro x rfl C W ⟨ok,limit⟩ count cover
  apply r x u H W C ok cover
  have bill : 8192*W.card*Box.price A x (2*H)≤Size.width (length A x) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8192 count)).trans fee
  exact combine (Size.clock A x) b limit bill

theorem separated (norm : Reset.marked A) :
    ∃ L K N, 0<L ∧ 0<K ∧ ∀ n≥N, ∃ H, 1≤H ∧ H<n ∧
      n*(n.size+1)≤L*H^5 ∧
      ∀ (x : Qualified A), length A x=n →
      ∀ (C : RawCircuit) (W : Finset ℕ), small A x C →
        covers A x H W C → ¬survives A x H C → Nat.sqrt n<K*W.card := by
  obtain ⟨k,F,r⟩ := total A norm
  let K := 8192*ConeRate.line (Cone.base j) (machine A)
  have good : 0<K := by
    unfold K ConeRate.line ConeRate.factor;positivity
  refine ⟨ConeRate.loss 1+1,K,max (max F 64) ((8192*(6*k+6))^2),Nat.succ_pos _,good,
    fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨u,v⟩ := max_le_iff.mp a
  obtain ⟨H,one,cap,scale,price⟩ := ConeRate.many (Cone.base j) (machine A) 8192 n v
  refine ⟨H,one,cap,scale.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩
  rintro x rfl C W ⟨ok,limit⟩ cover fail
  apply lt_of_not_ge
  intro few
  apply fail (r x u H W C ok cover _)
  exact combine (Size.clock A x) b limit (price _ few)

end
end CoastlineQ.Own.Windows
#print axioms CoastlineQ.Own.Windows.bounded
#print axioms CoastlineQ.Own.Windows.separated
