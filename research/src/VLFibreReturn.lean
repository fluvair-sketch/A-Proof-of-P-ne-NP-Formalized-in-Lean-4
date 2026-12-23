import VLFibreCard

/-!
The exact amount of side information for a reversible copy on the
minimal alternating fibre. This is an information bound. No such
reversibility restriction occurs in Complexitylib.P.
-/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Source (Word)
open DefectTensor (Axis)
open Function
variable {m b : ℕ}

def Reversible (m b : ℕ) : Prop :=
  ∃ (send : Word → Word × Axis b) (receive : Word × Axis b → Word),
    ∀ x ∈ sourceSet m, Range.Copy x (send x).1 ∧ receive (send x) = x

theorem pressure {Y : Type} [Fintype Y] (big : 41 ≤ m) (odd : m%2=1)
    (emit : Word → Word × Y) (ok : ∀ x ∈ sourceSet m, Range.Copy x (emit x).1)
    (inj : Set.InjOn emit (sourceSet m)) : 3^m ≤ Fintype.card Y := by
  have valid (t) : whole m t ∈ sourceSet m := source _ _
  have get (t) : ∃ p : Order m, ordered m p = (emit (whole m t)).1 := by
    have h := (copy_class (valid t)).mp (ok _ (valid t))
    rw [image_target big odd] at h
    exact h
  choose f spec using get
  let send := fun t => (f t,(emit (whole m t)).2)
  have one : Injective send := by
    intro t u eq
    apply inject_whole m
    apply inj (valid _) (valid _)
    apply Prod.ext
    · exact (spec t).symm.trans
        ((congrArg (ordered m) (congrArg Prod.fst eq)).trans (spec u))
    · have out := congrArg Prod.snd eq
      exact out
  have card := Fintype.card_le_of_injective send one
  rw [Fintype.card_prod,Fintype.card_prod] at card
  have non : 0 < Fintype.card (Order m) := Fintype.card_pos
  have le := Nat.le_of_mul_le_mul_left card non
  simpa [Digits] using le

theorem code (room : 3^m ≤ 2^b) : Reversible m b := by
  obtain ⟨e⟩ : Nonempty (Digits m ↪ Axis b) :=
    Embedding.nonempty_of_card_le (by simpa [Digits,Axis] using room)
  let split := invFun (whole m)
  let send := fun x => (ordered m (split x).1,e (split x).2)
  let receive := fun z : Word × Axis b =>
    word (invFun (ordered m) z.1) (invFun e z.2)
  refine ⟨send,receive,fun x hx => ?_⟩
  obtain ⟨p,d,rfl⟩ := complete _ hx
  have e1 : split (word p d) = (p,d) := leftInverse_invFun (inject_whole m) (p,d)
  constructor
  · apply (copy_class hx).mpr
    rw [targets]
    simp only [send,e1,ordered]
    exact ⟨source p 0,canonical p⟩
  · dsimp only [receive,send]
    rw [e1]
    exact congrArg₂ word (leftInverse_invFun (inject_ordered m) p)
      (leftInverse_invFun e.injective d)

theorem iff_bits (big : 41 ≤ m) (odd : m%2=1) : Reversible m b ↔ 3^m ≤ 2^b := by
  refine ⟨?_,code⟩
  rintro ⟨emit,receive,valid⟩
  have inj : Set.InjOn emit (sourceSet m) := by
    intro x hx y hy eq
    exact (valid x hx).2.symm.trans ((congrArg receive eq).trans (valid y hy).2)
  simpa only [DefectTensor.axis_size] using pressure big odd emit (fun x h => (valid x h).1) inj

theorem forty_two :
    len 41 = 2310 ∧
    (sourceSet 41).ncard = Nat.factorial 42 * 36472996377170786403 ∧
    (targetSet 41).ncard = Nat.factorial 42 ∧
    ¬Reversible 41 64 ∧ Reversible 41 65 := by
  have h := multiplicities (m:=41) (by decide) (by decide)
  rw [iff_bits (m:=41) (b:=64) (by decide) (by decide),
      iff_bits (m:=41) (b:=65) (by decide) (by decide)]
  exact ⟨rfl,h.1,h.2,by decide,by decide⟩

end
end VerifierLift.Fibre
