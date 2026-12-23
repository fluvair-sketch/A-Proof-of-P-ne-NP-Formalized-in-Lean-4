import WeightedCount
import Complexitylib.SAT.ThreeSAT.Headline

/-! A distinct ordered clause is counted at most once. The unary cost
of three variable indices bounds the logarithm of the number of
different constraint sets by O(L^(3/4)). -/
namespace VerifierLift.Count
noncomputable section
open Complexity Complexity.SAT Finset
variable {L m : ℕ}

abbrev Token (L : ℕ) := Fin (L+1) × Bool
abbrev Triple (L : ℕ) := Token L × Token L × Token L
def literal (a : Token L) : Lit := ⟨a.2,a.1.val⟩
def triple (a : Triple L) : Clause := [literal a.1,literal a.2.1,literal a.2.2]
def clauseSet (L : ℕ) := (univ : Finset (Triple L)).image triple
def cost (c : Clause) : ℕ := c.encode.length + 2
def allowed (L : ℕ) := catalog (clauseSet L) cost L

theorem inject_triple : Function.Injective (triple (L:=L)) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ ⟨⟨g,h⟩,⟨i,j⟩,⟨k,l⟩⟩ eq
  simp only [triple,literal,List.cons.injEq,Lit.mk.injEq,Fin.val_inj] at eq
  rcases eq with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,_⟩
  rfl

theorem cost_eq (a b c : Lit) :
    cost [a,b,c] = 14 + 2*(a.var+b.var+c.var) := by
  simp only [cost,Clause.length_encode,List.foldr_cons,Lit.encodeRaw_length,List.foldr_nil]
  omega

theorem universe_mass (hm : 0 < m) (L : ℕ) :
    ∑ c ∈ clauseSet L, weight m (cost c) ≤ (m:ℝ)^3 := by
  let w : Token L → ℝ := fun a => weight m (2*(a.1.val+1))
  have base : ∑ a, w a ≤ m := by
    rw [Fintype.sum_prod_type]
    simpa only [w,Fintype.sum_bool,← two_mul] using literal_sum hm (L+1)
  have one (x : Triple L) : weight m (cost (triple x)) ≤ w x.1 * (w x.2.1 * w x.2.2) := by
    unfold w
    rw [← weight_add,← weight_add]
    apply antitone
    rw [triple,cost_eq]
    simp only [literal]
    omega
  rw [clauseSet,Finset.sum_image (inject_triple.injOn)]
  refine (sum_le_sum fun x _ => one x).trans ?_
  have eq : ∑ x : Triple L, w x.1 * (w x.2.1 * w x.2.2) = (∑ i, w i)^3 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [eq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => nonneg _ _) base 3

theorem constraints (hm : 0 < m) (budget : L ≤ m^4) :
    (allowed L).card ≤ 2^(4*m^3) :=
  total_bound _ _ hm budget (universe_mass hm L)

theorem len_member {φ : CNF} {c : Clause} (hc : c ∈ φ) :
    cost c ≤ φ.encode.length := by
  induction φ with
  | nil => contradiction
  | cons a φ ih =>
    rw [CNF.encode_cons,List.length_append,List.length_append]
    rcases List.mem_cons.mp hc with rfl|h
    · unfold cost
      simp
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem dedup_cost (φ : CNF) : ∑ c ∈ φ.toFinset, cost c ≤ φ.encode.length := by
  induction φ with
  | nil => simp
  | cons a φ ih =>
    rw [CNF.encode_cons,List.length_append,List.length_append,List.toFinset_cons]
    change _ ≤ cost a + (CNF.encode φ).length
    by_cases h : a ∈ φ.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [sum_insert h]
      exact Nat.add_le_add_left ih _

theorem eligible {φ : CNF} (legal : φ.Is3CNF) (bound : φ.encode.length ≤ L) :
    φ.toFinset ∈ allowed L := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(dedup_cost φ).trans bound⟩
  intro c hc
  have mem := List.mem_toFinset.mp hc
  have len := legal c mem
  have lim := (len_member mem).trans bound
  rcases c with _|⟨a,_|⟨b,_|⟨c,_|⟨d,rest⟩⟩⟩⟩ <;> simp at len
  rw [cost_eq] at lim
  exact mem_image.mpr ⟨((⟨a.var,by omega⟩,a.sign),(⟨b.var,by omega⟩,b.sign),
    (⟨c.var,by omega⟩,c.sign)),mem_univ _,rfl⟩

end
end VerifierLift.Count
