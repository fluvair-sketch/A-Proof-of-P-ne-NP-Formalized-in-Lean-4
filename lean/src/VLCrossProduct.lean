import VLCrossRank

/-!
Turn a simultaneous agreement test into a product of response matrices.
All statements concern the actual two independent input ports, over ℝ.
There is no assumption about how an arbitrary output decoder operates.
-/
namespace VerifierLift.Cross
noncomputable section
open scoped Classical
open PNP.TriangleSimulation
variable {I J : Type} [Fintype I] [Fintype J]

def product (A B : Matrix I I ℝ) := Matrix.of fun i j => A i j * B i j

theorem price {A : Matrix I I ℝ} (L : Matrix I J ℝ) (R : Matrix J I ℝ) (eq : L*R=A) :
    A.rank≤Fintype.card J := by
  rw [← eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem product_le (A B : Matrix I I ℝ) :
    (product A B).rank≤A.rank*B.rank := by
  obtain ⟨L,R,e⟩ := Books.factors A
  obtain ⟨U,V,f⟩ := Books.factors B
  let X : Matrix I (Fin A.rank × Fin B.rank) ℝ :=
    Matrix.of fun i p => L i p.1 * U i p.2
  let Y : Matrix (Fin A.rank × Fin B.rank) I ℝ :=
    Matrix.of fun p j => R p.1 j * V p.2 j
  have pair : Fintype.card (Fin A.rank × Fin B.rank)=A.rank*B.rank := by simp
  refine (price X Y ?_).trans_eq pair
  ext i j
  change (X*Y) i j=A i j * B i j
  have g : A i j=∑ k, L i k*R k j := by rw [← Matrix.mul_apply,e]
  have h : B i j=∑ k, U i k*V k j := by rw [← Matrix.mul_apply,f]
  rw [g,h,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

def mask {U : Type} (r : I → I → U) : Matrix I I ℝ :=
  Matrix.of fun a b => if r a b=r a a then 1 else 0

theorem through {U : Type} {r : I → I → U} (y : I → J)
    (h : ∀ a b c, y b=y c → r a b=r a c) : (mask r).rank ≤ Fintype.card J := by
  let L : Matrix I J ℝ := Matrix.of fun a t =>
    if ∃ b, y b=t ∧ r a b=r a a then 1 else 0
  let R : Matrix J I ℝ := Matrix.of fun t b => if t=y b then 1 else 0
  apply price L R
  ext a b
  have iffEq : (∃ c, y c=y b ∧ r a c=r a a) ↔ r a b=r a a := by
    constructor
    · rintro ⟨c,m,e⟩;exact (h _ _ _ m).symm.trans e
    · exact fun e => ⟨b,rfl,e⟩
  simp [Matrix.mul_apply,L,R,mask,mul_ite,iffEq]

def segment (z : I → I → List Bool) (c : Probe) := fun (a b : I) => c.answer (z a b)
def channel (z : I → I → List Bool) (c : Probe) := (mask (segment z c)).rank
def report (cs : List Probe) (z : I → I → List Bool) (a b : I) :=
  cs.map (fun c => c.answer (z a b))
def cost (cs : List Probe) (z : I → I → List Bool) := (cs.map (channel z)).prod

theorem simultaneous (cs : List Probe) (z : I → I → List Bool) :
    (mask (report cs z)).rank≤cost cs z := by
  induction cs with
  | nil =>
    change (mask (report [] z)).rank≤1
    exact (through (r:=report [] z) (fun _ => ()) (fun _ _ _ _ => rfl)).trans_eq
      Fintype.card_unit
  | cons c cs ih =>
    have h : mask (report (c::cs) z)=product (mask (segment z c)) (mask (report cs z)) := by
      ext i j
      simp only [mask,product,Matrix.of_apply,report,List.map_cons,List.cons.injEq,segment]
      split_ifs <;> simp_all
    rw [h]
    exact (product_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem diagonal (cs : List Probe) (z : I → I → List Bool) :
    Fintype.card I ^ 2 ≤ support (mask (report cs z)) * cost cs z :=
  (sparse_rank (A:=mask (report cs z)) (by intro; simp [mask])).trans
    (Nat.mul_le_mul_left _ (simultaneous _ _))

end
end VerifierLift.Cross
