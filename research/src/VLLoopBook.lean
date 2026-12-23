import VLLoopLower

/-!
Use the actual signed change at entry (18,19) as the common
replacement in the original book. On the canonical slots it is the
oblique projection with columns e_w - e_root. Its complementary
matrix sends each live coordinate to the root.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open PNP Replay
open Complexity BarrierRoundTrip
open Shores (span)
open Source (Word)
open BarrierRoundTrip.Positive.Lap (ticket mid)
variable {x a b w : Word}

abbrev SlotX (x : Word) := Replay.Slot (3*span x)

def name (x a : Word) : SlotX x :=
  if e : a.length=span x then (BarrierRoundTrip.Positive.Lap.onto (BarrierRoundTrip.Positive.Lap.recover e).1).choose
  else ⟨0,by positivity⟩

theorem named (e : a.length=span x) : BarrierRoundTrip.Positive.Lap.word (name x a) = ticket x a := by
  rw [name,dite_eq_left e]
  exact (BarrierRoundTrip.Positive.Lap.onto (BarrierRoundTrip.Positive.Lap.recover e).1).choose_spec

theorem distinct (ea : a.length=span x) (eb : b.length=span x) :
    name x a = name x b ↔ a=b := by
  refine ⟨fun h => ?_,fun e => by rw [e]⟩
  have eq := congrArg (fun i : SlotX x => mid x (BarrierRoundTrip.Positive.Lap.word i)) h
  simp only [named ea,named eb,(BarrierRoundTrip.Positive.Lap.recover ea).2,(BarrierRoundTrip.Positive.Lap.recover eb).2] at eq
  exact eq

def active (x : Word) := (real x).image (name x)

theorem active_card (x : Word) : (active x).card = count x :=
  Finset.card_image_of_injOn fun a ha b hb =>
    (distinct (real_mem.mp ha).1.1 (real_mem.mp hb).1.1).mp

theorem active_iff (e : w.length=span x) : name x w ∈ active x ↔ live x w := by
  constructor
  · intro h
    obtain ⟨u,mem,eq⟩ := Finset.mem_image.mp h
    have t := real_mem.mp mem
    exact (distinct t.1.1 e).mp eq ▸ t
  exact fun h => Finset.mem_image_of_mem _ (real_mem.mpr h)

theorem root_off (x : Word) : name x (root x) ∉ active x :=
  fun h => ((active_iff (base x).1).mp h).2 rfl

def matrix (x : Word) : Square (3*span x) := Matrix.of fun i j =>
  if j ∈ active x then (if i=j then 1 else 0) - (if i=name x (root x) then 1 else 0)
  else 0

/-- The original labels, not just equality of ranks. -/
theorem named_difference (ha : a.length = span x) (hw : w.length = span x) :
    matrix x (name x a) (name x w) = changeT x (a,.inr w) L0 L1 := by
  rw [at_change]
  simp only [matrix,Matrix.of_apply,active_iff hw,distinct ha hw,distinct ha (base x).1]

theorem inactive_col {j : SlotX x} (h : j ∉ active x) (i : SlotX x) :
    matrix x i j = 0 := by simp [matrix,h]

theorem row_eq {i : SlotX x} (h : i ∈ active x) (j : SlotX x) :
    matrix x i j = (1 : Square (3*span x)) i j := by
  have diff : i ≠ name x (root x) := fun eq => root_off x (eq ▸ h)
  by_cases e : j ∈ active x
  · simp [matrix,e,diff,Matrix.one_apply]
  · have ne : i≠j := fun p => e (p ▸ h)
    simp [matrix,e,ne]

theorem fixed (x : Word) : matrix x * matrix x = matrix x := by
  ext i j
  rw [Matrix.mul_apply]
  have e : ∀ k, matrix x i k * matrix x k j =
      matrix x i k * (1 : Square (3*span x)) k j := by
    intro k
    by_cases hk : k ∈ active x
    · rw [row_eq hk]
    · rw [inactive_col hk,zero_mul,zero_mul]
  simp_rw [e]
  rw [← Matrix.mul_apply,Matrix.mul_one]

theorem accounting (x : Word) :
    (matrix x).rank = count x ∧ (1-matrix x).rank = 2^(3*span x)-count x := by
  have a : (matrix x).rank ≤ (active x).card := by
    rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    exact fun j h => funext (inactive_col h)
  have b : (1-matrix x).rank ≤ (active x)ᶜ.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i off
    have hi : i ∈ active x := by simpa using off
    funext j
    change (1-matrix x) i j = 0
    rw [Matrix.sub_apply,row_eq hi,sub_self]
  have sz : (active x)ᶜ.card+(active x).card=2^(3*span x) := by
    rw [Finset.card_compl_add_card,Fintype.card_fin]
  have lo := Determinant.rank_add_le (1-matrix x) (matrix x)
  rw [sub_add_cancel,Matrix.rank_one,Fintype.card_fin] at lo
  rw [← active_card]
  omega

theorem integer (x : Word) :
    Determinant.Dyadic 0 (1-matrix x) ∧ Determinant.Dyadic 0 (matrix x) := by
  have unit (i j : SlotX x) : Grid 1 1 ((1 : Square (3*span x)) i j) := by
    rw [Matrix.one_apply]
    split
    · exact ⟨1,by simp⟩
    · exact grid_zero _ _
  have mat (i j) : Grid 1 1 (matrix x i j) := by
    by_cases hit : j ∈ active x
    · have h := (unit i j).sub (unit i (name x (root x)))
      simpa only [matrix,Matrix.of_apply,ite_eq_left hit,Matrix.one_apply] using h
    · rw [inactive_col hit]
      exact grid_zero _ _
  have clear (C : Square (3*span x)) (c : ∀ i j, Grid 1 1 (C i j)) :
      Determinant.Dyadic 0 C := by
    intro i j
    obtain ⟨z,h⟩ := c i j
    exact ⟨z,by simpa only [pow_zero,one_mul] using h⟩
  exact ⟨clear _ (fun i j => (unit i j).sub (mat i j)),clear _ mat⟩

theorem book (x : Word) :
    ∃ u : Book (3*span x), u.run.F=0 ∧ u.run.Zhat=matrix x ∧
    u.first.G = 0 ∧ u.second.G = 0 ∧ u.first.L = 0 ∧ u.second.L = 0 ∧
    ∀ q, Accurate u q ∧ u.first.price q = q*(2^(3*span x)-count x) ∧
      u.second.price q=q*count x ∧ u.total q=q*2^(3*span x) := by
  obtain ⟨u,f,z,g₁,g₂,l₁,l₂,charge⟩ := Books.settle (matrix x) (integer x).1 (integer x).2
  refine ⟨u,f,z,g₁,g₂,l₁,l₂,fun q => ?_⟩
  obtain ⟨ok,a,b⟩ := charge q
  rw [(accounting x).2] at a
  rw [(accounting x).1] at b
  have le : count x ≤ 2^(3*span x) := by
    rw [← active_card]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  exact ⟨ok,a,b,by rw [Book.total,a,b,← Nat.mul_add,Nat.sub_add_cancel le]⟩

end
end VerifierLift.Loop
