import VLSignalPoint

/-!
The rank-one correction carries the actual number c of transpositions.
The common test point is constant. No activation oracle is used in
choosing its entries, and the matrix size is always 64.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Residue Fraction Matrix
variable {q c : ℕ}

def old : Square 6 := 1-vecMulVec w (e 0)-edge 2 2
def core : Square 6 := old-edge 3 3

theorem whole : height 0 w := (integer 0).sub (integer 1)

theorem old_int : Clear 0 old :=
  (unit_clear.minus (dyad whole (integer 0))).minus (dyad (integer _) (integer _))
theorem core_int : Clear 0 core := old_int.minus (dyad (integer _) (integer _))

def twoRows : Finset I := {0,2}
def threeRows : Finset I := {0,2,3}

theorem old_zero (i : I) (h : i∈twoRows) : old i=0 := by
  simp only [twoRows,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> funext j <;>
    norm_num [old,edge,vecMulVec_apply,w,Fraction.e,Matrix.one_apply]

theorem core_zero (i : I) (h : i∈threeRows) : core i=0 := by
  simp only [threeRows,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> funext j <;>
    norm_num [core,old,edge,vecMulVec_apply,w,Fraction.e,Matrix.one_apply]

theorem restricted {A : Square 6} {S : Finset I} (h : ∀ i∈S, A i=0) :
    A.rank≤64-S.card := by
  have sub : Function.support A ⊆ ↑((Finset.univ : Finset I)\S) := by
    intro i a
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun b => a (h _ b)⟩
  have b := Matrix.rank_le_card_of_support_subset A (Finset.univ\S) sub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at b
  exact b

theorem old_price (q : ℕ) : quote q old (q*62) := by
  have z := restricted old_zero
  rw [show twoRows.card=2 by decide] at z
  exact exact_quote (r:=62) old_int z q

theorem core_price (q : ℕ) : quote q core (q*61) := by
  have z := restricted core_zero
  rw [show threeRows.card=3 by decide] at z
  exact exact_quote (r:=61) core_int z q

def beta (c : ℕ) : ℝ := c-tiny 1
def direction (c : ℕ) : Vec 6 := e 0 + beta c • e 2
def tilt (q : ℕ) : Vec 6 := w+(2:ℝ)^q • e 3
def correction (c : ℕ) (v : Vec 6) : Square 6 := vecMulVec (e 2-beta c • v) (e 2)

theorem beta_height {x : Vec 6} (a : height 0 x) (c : ℕ) : height 1 (beta c • x) := by
  rw [beta,sub_smul]
  have z : height 0 ((c:ℝ) • x) := by simpa using a.scale (c:ℤ)
  exact (z.raise (by decide : 0≤1)).sub (a.divide 1)

theorem direction_height (c : ℕ) : height 1 (direction c) :=
  ((integer 0).raise (by decide : 0≤1)).add (beta_height (integer 2) c)

theorem tilt_height (q : ℕ) : height 0 (tilt q) := whole.add ((integer 3).power q)

theorem charge {v : Vec 6} (a : height 0 v) (q c : ℕ) :
    quote q (correction c v) (q+1) :=
  cost_one (((integer 2).raise (by decide : 0≤1)).sub (beta_height a c)) (integer 2) q

theorem read (c : ℕ) : direction c ⬝ᵥ emb I z=2*(c:ℝ) := by
  rw [direction,add_dotProduct,smul_dotProduct,(Raw.eval _ _).1,(Raw.eval _ _).1,
    coordinates.1,coordinates.2.2.1,smul_eq_mul,beta,tiny]
  ring

end
end VerifierLift.Signal
