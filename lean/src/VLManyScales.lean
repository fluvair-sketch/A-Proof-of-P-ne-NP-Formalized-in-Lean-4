import VLManyDensity
import VLManyPrice

/-!
Table census on ordinary raw inputs. One data address is one table
and one query, instead of a list of counterexamples. The entire price
deficit from the all-swap value counts tables passing every local row.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open PNP.TriangleSimulation
open Inventory (domain Row)
open Many (panel active order precision)
variable {m d L q : ℕ}

def number (m : ℕ) := m^(m^2+5)
def width (m : ℕ) := 17+2*number m
def ceiling (m : ℕ) := width m+number m
def bits (m : ℕ) := 32+5*(m*(m^2+5))
def flag (m d L : ℕ) (p : Raw m) (u : Row L) := bad d p u.val
def count (m d L : ℕ) := (active (flag m d L)).card
def populationTensor (m d L : ℕ) := panel (Fin 17) (flag m d L)
def rank (m d L : ℕ) := width m+count m d L

theorem width_eq (m : ℕ) : order (Fin 17) (Raw m)=width m := by
  unfold order Port
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
    tables,Nat.mul_comm _ 2]
  rfl

theorem partition (m d L : ℕ) :
    count m d L+pass m d L=number m := by
  have eq : active (flag m d L)=(Finset.univ : Finset (Raw m)) \ good m d L := by
    ext p
    rw [Many.activated,Finset.mem_sdiff,good,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,not_forall,exists_prop]
    constructor
    · rintro ⟨u,h⟩;exact ⟨u.val,u.property,h⟩
    · rintro ⟨u,h,r⟩;exact ⟨⟨u,h⟩,r⟩
  rw [count,eq,pass,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ,tables,number]

theorem balance (m d L : ℕ) : rank m d L+pass m d L=ceiling m :=
  by rw [rank,Nat.add_assoc,partition,ceiling]

theorem enough (m : ℕ) : precision (width m) (bits m) := by
  let e := m*(m^2+5)
  have k : number m≤2^e := by
    rw [show e=m*(m^2+5) from rfl,pow_mul,number]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have room : 3*width m ≤ 2^(e+6) := by
    rw [pow_add,width]
    have nz : 0<(2:ℕ)^e := by positivity
    omega
  have h := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left room 5)
  have p : 4*(2^(e+6))^5=2^bits m := by
    rw [← pow_mul,show (4:ℕ)=2^2 by rfl,← pow_add]
    congr 1
    change 2+(e+6)*5=32+5*e
    omega
  exact h.trans_eq p

theorem measurement (m d L : ℕ) :
    IsLeast {r | Width (populationTensor m d L) r} (rank m d L) ∧
    (∀ q, precision (width m) q →
      IsLeast {p | Pay (populationTensor m d L) q p} (q*rank m d L)) ∧
    (∀ a : Raw m, ∀ u : Row L, let X := populationTensor m d L (.inr (a,u))
      X*X=1 ∧ X.rank=width m) ∧
    rank m d L+pass m d L=ceiling m := by
  have h := Many.optimal (Fin 17) (flag m d L)
  rw [width_eq] at h
  refine ⟨h.1,h.2,fun a u => ?_,balance _ _ _⟩
  rw [← width_eq]
  have g := Many.genuine (D:=Fin 17) (flag m d L) a u
  refine ⟨g.1.trans ?_,g.2⟩
  ext i j
  by_cases e : i=j <;> simp [Matrix.one_apply,e]

theorem count_price (m d L : ℕ) :
    IsLeast {p | Pay (populationTensor m d L) (bits m) p}
      (bits m * rank m d L) ∧
    bits m * rank m d L + bits m * pass m d L = bits m * ceiling m :=
  ⟨(measurement m d L).2.1 _ (enough _),by rw [← Nat.mul_add,balance]⟩

theorem full (m d L : ℕ) :
    (High m d L ↔ rank m d L=ceiling m) ∧
    (Low m d L ↔ rank m d L<ceiling m) := by
  have z := balance m d L
  rw [(bands m d L).1,(bands m d L).2,← empty]
  omega

theorem ternary {d L : ℕ} (lost : loses 3 d L) :
    IsLeast {r | Width (populationTensor 3 d L) r} 14348924 ∧
    IsLeast {p | Pay (populationTensor 3 d L) 128 p} 1836662272 := by
  have a := measurement 3 d L
  have eq := (full _ _ _).1.mp ((bands _ _ _).1.mpr lost)
  have cost := a.2.1 128 (by unfold precision width number;decide)
  rw [eq] at cost
  have w := a.1
  rw [eq] at w
  exact ⟨w,cost⟩

end
end VerifierLift.Single
