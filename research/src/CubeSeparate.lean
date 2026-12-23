import CubeWindow

/-! One legal context separates all displayed slots from all suppressed
slots. It does not distinguish two suppressed slots. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity Complexity.SAT CoastlineQ.Own.Port PNP.Replay
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section
variable {E F r h : ℕ} (b : Board F) (ι : Slot E ↪ Slot F)
variable {q : PNP.Transfer.Reader}

private theorem fresh_word (n : ℕ) (f : Slot E → W) (more : E<n)
    (lengths : ∀ i, (f i).length=n) :
    ∃ v : W, v.length=n ∧ ∀ i, ¬v <+: f i := by
  have u : (Finset.univ.image f).card ≤ 2^E := by
    simpa only [Finset.card_univ,Slot,Fintype.card_fin] using
      (Finset.card_image_le (s:=Finset.univ) (f:=f))
  have avoid : ¬Coast.Native.words n ⊆ Finset.univ.image f := by
    intro sub
    have size := (Finset.card_le_card sub).trans u
    rw [CoastlineQ.Own.Cylinder.card n] at size
    exact (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) more).not_ge size
  obtain ⟨v,w,off⟩ := Finset.not_subset.mp avoid
  have len := (Coast.Native.words_iff _ _).mp w
  refine ⟨v,len,fun i e => ?_⟩
  have g := List.prefix_iff_eq_take.mp e
  rw [len,← lengths i,List.take_length] at g
  exact off (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,g.symm⟩)

theorem unused (b : Board E) :
    ∃ v : W, v.length=b.depth ∧ ∀ i, ¬v <+: b.label i := by
  apply fresh_word _ _ _ b.label_size
  rw [Board.depth,Crossing.dim b.valid]
  unfold Coast.Native.trialBitLength
  omega

theorem separation (sol : Fill.solvesAll q) :
    ∃ v : W, let f := fun z => q.answers (panel b ι).commonCNF.encode (z++v)
             f b.base=true ∧ ∀ i, f (b.codes i).encode=true ↔ i∈rest ι := by
  let p := panel b ι
  obtain ⟨v,size,no⟩ := unused p
  let f := fun z => q.answers p.commonCNF.encode (z++v)
  have on : f b.base=true := (sol p p.label p.depth _).mpr (extensions p _ size.le)
  refine ⟨v,on,fun i => ⟨fun hit => ?_,fun out => (silent b ι sol out v).trans on⟩⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => ?_⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact no j ((p.extension_iff j v size.le).mp ((sol p p.label p.depth _).mp hit))

theorem scan (φ : W) (Q : W → W → Bool) (S : Finset (Slot F)) (u : W)
    (cost : S.card≤r) :
    ∃ d : Dialogue Bool r h, Legal Q φ d ∧ d.call b.base=u ∧
      ∀ i∈S, d.call (b.codes i).encode=b.row i := by
  induction r generalizing S with
  | zero =>
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero cost)
    exact ⟨.stop u,trivial,rfl,by simp [e]⟩
  | succ r ih =>
    by_cases pos : S.Nonempty
    · obtain ⟨i,p⟩ := pos
      obtain ⟨t,l,a,k⟩ := ih (S.erase i) (by rw [Finset.card_erase_of_mem p];omega)
      let next := fun o : Option Bool =>
        if o=some false then (Dialogue.stop (r:=r) (h:=h) (b.row i)) else t
      refine ⟨.read (b.site i) next,?_,?_,fun j m => ?_⟩
      · intro x
        dsimp only [next]
        split
        · trivial
        exact l
      · rw [Dialogue.call,Dialogue.run,(b.single i).2.2.1]
        exact a
      rw [Dialogue.call,Dialogue.run]
      dsimp only [next]
      by_cases g : j=i
      · subst j
        rw [ite_eq_left (b.probe.mpr rfl)]
        rfl
      rw [ite_eq_right (mt b.probe.mp g)]
      exact k _ (Finset.mem_erase.mpr ⟨g,m⟩)
    exact ⟨.stop u,trivial,rfl,fun _ k => (pos ⟨_,k⟩).elim⟩

end
end KnotRoundTrip.Next.Saturation
