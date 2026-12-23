import VLSignalSharp

/-!
The true 19-by-19 candidate slices, each extended by 45 untouched
coordinates. The new history sums these actual permutations. It does
not replace the sum by the product of the permutations, and it never
uses the count of active slices to generate one entry.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Matrix Fraction
variable {U : Type}

def place : Carrier → I
  | .inl d => ⟨d.val+2,by change _<64;omega⟩
  | .inr (_,false) => 0
  | .inr (_,true) => 1

theorem moves (d : Fin 17) :
    place (.inl d)≠0 ∧ place (.inl d)≠1 := by
  have a : (place (.inl d)).val=d.val+2 := rfl
  have b : (0:I).val=0 := rfl
  have c : (1:I).val=1 := rfl
  exact ⟨fun e => by rw [e] at a;omega,fun e => by rw [e] at a;omega⟩

theorem place_inj : Function.Injective place := by
  rintro (i|⟨_,a⟩) (j|⟨_,b⟩) h
  · have e := congrArg Fin.val h
    change i.val+2=j.val+2 at e
    exact congrArg Sum.inl (Fin.ext (Nat.add_right_cancel e))
  · cases b
    · exact ((moves i).1 h).elim
    · exact ((moves i).2 h).elim
  · cases a
    · exact ((moves j).1 h.symm).elim
    · exact ((moves j).2 h.symm).elim
  · cases a <;> cases b <;> simp [place] at h ⊢

def trans (i : I) := if i=0 then (1:I) else if i=1 then 0 else i
def exchange : Square 6 := 1+delta 1
def slice (V : U → Prop) (u : U) : Square 6 := if V u then exchange else 1

theorem exchange_at (i j : I) : exchange i j = if trans i=j then 1 else 0 := by
  by_cases a : i=0
  · subst i
    norm_num [exchange,delta,vecMulVec_apply,w,Fraction.e,Matrix.one_apply,trans]
  by_cases b : i=1
  · subst i
    norm_num [exchange,delta,vecMulVec_apply,w,Fraction.e,Matrix.one_apply,trans]
  simp [exchange,delta,vecMulVec_apply,w,Fraction.e,Matrix.one_apply,trans,a,b,Ne.symm a,Ne.symm b]

theorem exchange_index (i : Carrier) : trans (place i)=place (VerifierLift.exchange i) := by
  rcases i with d|⟨⟨⟩,b⟩
  · simp [trans,(moves d).1,(moves d).2,VerifierLift.exchange]
  · cases b <;> rfl

theorem actual_slice (V : U → Prop) (u : U) :
    (slice V u).submatrix place place = VerifierLift.tensor V (.inr u) ∧
    (∀ i j : I, (i≠0 ∧ i≠1) → slice V u i j=(1:Square 6) i j) := by
  constructor
  · ext i j
    by_cases h : V u
    · simp [slice,h,VerifierLift.tensor,exchange_at,exchange_index,place_inj.eq_iff,swapM]
    · simp [slice,h,VerifierLift.tensor,Matrix.one_apply,place_inj.eq_iff]
  · rintro i j ⟨a,b⟩
    by_cases h : V u <;> simp [slice,h,exchange_at,trans,a,b,Matrix.one_apply]

variable [Fintype U]
def count (V : U → Prop) := (Finset.univ.filter V).card

def run (V : U → Prop) : Run 6 where
  replay := ⟨Fintype.card U,fun _ => 1⟩
  fast := ⟨Fintype.card U,fun j => slice V ((Fintype.equivFin U).symm j)⟩

theorem actual_run (V : U → Prop) :
    DefectBill.change (run V)=delta (count V) := by
  let f := (Fintype.equivFin U).symm
  have sum : (run V).Zhat-(run V).F = ∑ u : U, (slice V u - 1) := by
    change (∑ i, slice V (f i))-(∑ _ : Fin (Fintype.card U), (1:Square 6))=_
    rw [← Finset.sum_sub_distrib]
    exact Equiv.sum_comp f (fun u => slice V u-1)
  have item (u : U) : slice V u - 1 = if V u then delta 1 else 0 := by
    by_cases h : V u <;> simp [slice,exchange,h]
  rw [DefectBill.change,sum]
  simp_rw [item]
  rw [← Finset.sum_filter,Finset.sum_const]
  change count V • delta 1=delta (count V)
  ext i j
  simp [delta,Matrix.smul_apply,nsmul_eq_mul]

theorem activation (V : U → Prop) : 0<count V ↔ ∃ u, V u := by
  simp [count,Finset.card_pos,Finset.Nonempty]

theorem cost (V : U → Prop) {q : ℕ} (hq : 7≤q) (noWrap : 2*Fintype.card U<2^q) :
    IsLeast {r | Width (VerifierLift.tensor V) r} (19+if ∃ u, V u then 1 else 0) ∧
    IsLeast {p | Pay (VerifierLift.tensor V) q p} (q*(19+if ∃ u, V u then 1 else 0)) ∧
    (∀ literal, IsLeast (costs false literal q (run V)) (q*64+if ∃ u, V u then 1 else 0)) ∧
    (∀ literal, IsLeast (costs true literal q (run V)) (q*64+if ∃ u, V u then 2 else 0)) := by
  have le : 2*count V<2^q := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) noWrap
  have r : VerifierLift.optimum V=(19+if ∃ u, V u then 1 else 0) := by
    by_cases h : ∃ u, V u <;> simp [VerifierLift.optimum,flag,h]
  refine ⟨by rw [← r];exact exact_CP V, by rw [← r];exact seven V hq,fun j => ?_,fun j => ?_⟩
  · have p := optimum false j (actual_run V) hq le
    by_cases h : ∃ u, V u
    · simpa [extra,Nat.ne_of_gt ((activation V).mpr h),h] using p
    · simpa [extra,Nat.eq_zero_of_not_pos (mt (activation V).mp h),h] using p
  · have p := optimum true j (actual_run V) hq le
    by_cases h : ∃ u, V u
    · simpa [extra,Nat.ne_of_gt ((activation V).mpr h),h] using p
    · simpa [extra,Nat.eq_zero_of_not_pos (mt (activation V).mp h),h] using p

end
end VerifierLift.Signal
