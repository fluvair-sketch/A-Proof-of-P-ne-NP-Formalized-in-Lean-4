import SparseTape

/-! A source-sensitive inequality for static wiring. Public bits may
be used arbitrarily by the XOR/AND gates. Only the set of additionally
available candidate addresses is fixed before seeing the source. -/
namespace VerifierLift.Sparse
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables VerifierLift.Hybrid
open DefectTensor (Axis)
open Parity (F Aff Computes Wire)
variable {n r L q k : ℕ}

abbrev Input (A : Finset (Index L)) := (↥A → F) × Raw L
def present (A : Finset (Index L)) (x : Word) : Input A :=
  (fun w => tab L x w.val,tape L x)
def Solves (A : Finset (Index L)) (q k : ℕ) :=
  ∃ f : Wire (Input A), Computes k f ∧
    ∀ x : Word, x.length ≤ L → (f (present A x) ≠ 0 ↔ x ∈ Source.expensive q)

theorem weaken {A : Finset (Index L)} (h : Solves A q k) : Hybrid.Charge L q k := by
  obtain ⟨f,hf,ok⟩ := h
  let view : Table L × Raw L → Input A := fun z => (fun w => z.1 w.val,z.2)
  have lin : Aff view := by intro u v; ext i <;> simp [view]
  exact ⟨_,hf.pull lin,ok⟩

theorem hidden {A : Finset (Index L)} (small : A.card < 2^n) :
    ∃ s : Axis n, ∀ r (v : Controls r), present A (rawWord s v) =
      (0,tape L (rawWord s v)) := by
  let seen := A.image fun w => project n w.val
  have less : seen.card < (Finset.univ : Finset (Axis n)).card := by
    rw [Finset.card_univ,DefectTensor.axis_size]
    exact Finset.card_image_le.trans_lt small
  obtain ⟨s,_,absent⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  refine ⟨s,fun r v => Prod.ext ?_ rfl⟩
  funext w
  have no : ¬ ThreeSAT.Witness (rawWord s v) w.val.val := by
    intro ok
    exact absent (Finset.mem_image.mpr ⟨_,w.property,(lock ok).1⟩)
  simp [present,tab,no]

private theorem complement {V : Type} [AddCommGroup V] [Module F V]
    {f : Wire V} (hf : Computes k f) : Computes k (fun x => f x + 1) := by
  obtain ⟨m,le,G,b,g⟩ := hf
  exact ⟨m,le,G,b,.plus g (.const 1)⟩

theorem lower (hq : 15 ≤ q) {A : Finset (Index L)} (sol : Solves A q k)
    (budget : lengthAt n r ≤ L) :
    2^n ≤ A.card ∨ r ≤ k+1 := by
  by_cases fit : 2^n ≤ A.card
  · exact Or.inl fit
  right
  obtain ⟨s,zero⟩ := hidden (lt_of_not_ge fit)
  obtain ⟨f,hf,ok⟩ := sol
  let e : Controls r → Input A := fun v => (0,tape L (rawWord s v))
  have he : Aff e := by
    intro u v
    apply Prod.ext
    · simp [e]
    · exact tape_affine s r L u v
  have detect (v : Controls r) : f (e v) + 1 = 0 ↔ v = 0 := by
    have valid := ok (rawWord s v) ((raw_length s v).trans_le budget)
    rw [Source.threshold hq,zero,verdict] at valid
    exact (show ∀ a : F, a+1 = 0 ↔ a ≠ 0 by decide) (f (e v)) |>.trans valid
  simpa only [Fintype.card_fin] using Parity.cube he (complement hf) detect

theorem raw_lower (hq : 15 ≤ q) (sol : Hybrid.TapeCharge L q k) (budget : 14*(r+1) ≤ L) :
    r ≤ k+1 := by
  obtain ⟨f,hf,ok⟩ := sol
  have proj : Aff (fun z : Input (∅ : Finset (Index L)) => z.2) := by
    intro x y; simp
  have s : Solves (∅ : Finset (Index L)) q k := ⟨_,hf.pull proj,ok⟩
  exact (lower hq s (n:=0) (r:=r) (by unfold lengthAt;omega)).resolve_left (by simp)

theorem required (hq : 15 ≤ q) {A : Finset (Index L)} (sol : Solves A q k)
    (budget : n*n + 15*n + 14*k + 42 ≤ L) :
    2^n ≤ A.card :=
  (lower hq sol (n:=n) (r:=k+2) (by unfold lengthAt;omega)).resolve_right (by omega)

end
end VerifierLift.Sparse
