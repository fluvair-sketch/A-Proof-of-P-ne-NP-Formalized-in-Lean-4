import ResidueCount

/-! One common free column defeats the whole advice menu on every
sufficiently large length. Finite products and compactness suffice.
There is no independence assumption on computations at different
lengths, which may query each other's columns. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open Filter Topology
variable {n m : ℕ}
def losses (U : BooleanOracle) (m k : ℕ) :=
  (range k).biUnion (reject U m)

theorem geometric (U : BooleanOracle) (m k : ℕ) (h : k≤m) :
    2^k*(losses U m k).card+Fintype.card (Section m) ≤ 2^k*Fintype.card (Section m) := by
  induction k with
  | zero => simp [losses]
  | succ k ih =>
    have l : losses U m (k+1)=reject U m k ∪ losses U m k := by
      rw [losses,range_add_one,biUnion_insert];rfl
    have a := marginal U k (m:=m) h
    have b := ih (by omega)
    rw [l]
    have j := Nat.mul_le_mul_left (2^(k+1)) (card_union_le (reject U m k) (losses U m k))
    rw [mul_add] at j
    rw [pow_succ' 2 k,mul_assoc,mul_assoc,mul_assoc] at j
    rw [pow_succ' 2 k,mul_assoc] at a
    rw [pow_succ' 2 k,mul_assoc,mul_assoc]
    omega

theorem piecewise (U : BooleanOracle) (m : ℕ) :
    ∃ f : Deck, ∀ n < m, passes U n f := by
  have e : 0<Fintype.card (Section m) := Fintype.card_pos
  have p := geometric U m m le_rfl
  by_contra! q
  have k : (univ : Finset (Section m)) ⊆ losses U m m := by
    intro y _
    obtain ⟨n,h,t⟩ := q (extend y)
    exact mem_biUnion.mpr ⟨n,mem_range.mpr h,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  have g := Nat.mul_le_mul_left (2^m) (card_le_card k)
  rw [card_univ] at g
  omega

theorem locally (f : Deck) (m : ℕ) : ∀ᶠ g in 𝓝 f, agrees m f g := by
  induction m with
  | zero => exact Eventually.of_forall (fun _ _ h => (Nat.not_lt_zero _ h).elim)
  | succ m ih =>
    have v : ∀ᶠ g : Deck in 𝓝 f, g m=f m := (continuous_apply m).continuousAt.eventually
      ((isOpen_discrete ({f m} : Set (Data m))).eventually_mem (Set.mem_singleton _))
    refine (ih.and v).mono fun g a i h => ?_
    by_cases e : i=m
    · subst i;exact a.2.symm
    exact a.1 i (by omega)

def event (U : BooleanOracle) (n : ℕ) := {f : Deck | passes U n f}
theorem closed (U : BooleanOracle) (n : ℕ) : IsClosed (event U n) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro f e
  exact (locally f (budget n+6*n+4)).mono (fun _ a t => e ((hold a).mpr t))

theorem common (U : BooleanOracle) : ∃ B, ∀ n, ripe n → hard n (close U B) := by
  have p : ∀ s : Finset ℕ, (⋂ n∈s, event U n).Nonempty := by
    intro s
    obtain ⟨f,h⟩ := piecewise U (s.sup id+1)
    exact ⟨f,Set.mem_iInter₂.mpr fun i t => h i
      (Nat.lt_succ_of_le (le_sup (f:=id) t))⟩
  obtain ⟨f,u⟩ := CompactSpace.iInter_nonempty (closed U) p
  exact ⟨page f,fun n => Set.mem_iInter.mp u n⟩

end
end KnotRoundTrip.Next.Residue
