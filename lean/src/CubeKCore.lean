import CubeKGate

/-! The normal form restricted to a set of original checks. Projection
uses Boolean existence. One witness and any positive number of witnesses
turn on the very same extra cell. Faces are compared without changing
the chosen candidate. -/
namespace KnotRoundTrip.Next.Saturation.Drop
open Complexity BarrierRoundTrip FinalWeave.Cube FinalWeave.Kernel
open Feedback.Native
open scoped Classical
noncomputable section
variable {p c y z : W} {S T : Finset W} {q : Polynomial ℕ}

def passAll (p c : W) (S : Finset W) := ∀ y∈S, demand p c y
def restrictTo (p c : W) (S : Finset W) := normal (decide (¬passAll p c S))

theorem to_list : passAll p c S ↔ ∀ y∈S.toList, demand p c y := by
  simp only [passAll,Finset.mem_toList]

theorem from_code (u : agrees p c S.toList) : restrictTo p c S=normal false := by
  rw [restrictTo,decide_eq_false (not_not.mpr (to_list.mpr u.2))]

theorem retained (miss : ¬demand p c y) (inS : y∈S) :
    restrictTo p c S=normal true :=
  congrArg normal (decide_eq_true (show ¬passAll p c S from fun t => miss (t y inS)))

theorem many (miss : ¬demand p c y) (inS : y∈S) (T : Finset W) :
    restrictTo p c (S∪T)=normal true ∧ output (restrictTo p c (S∪T))=0xd93 :=
  let h := retained miss (Finset.mem_union.mpr (Or.inl inS) : y∈S∪T)
  ⟨h,(congrArg output h).trans words.2⟩

theorem lifted (ty : ∀ y∈S, y.length=Shore.width p)
    (miss : restrictTo p c S=normal true) (h : Contract q) :
    folded q p c=normal true := by
  have no : ¬Crossing.Full p c := by
    intro full
    have g : passAll p c S := fun x k => full.2 _ (ty _ k)
    rw [restrictTo,decide_eq_false (not_not.mpr g)] at miss
    exact nonunit (miss ▸ words.1)
  rw [cellwise h,decide_eq_true no]

theorem negative (core : Core p T) : p∉Shore.Q := by
  intro positive
  obtain ⟨_,c,l,g⟩ := (Shore.original _).mp positive
  exact core.whole ⟨c,l,fun y a => g y (core.typed y (Finset.mem_toList.mp a))⟩

theorem whole (core : Core p T) (l : c.length≤p.length^3) :
    restrictTo p c T=normal true := by
  have bad : ¬passAll p c T := fun t => core.whole ⟨c,l,to_list.mp t⟩
  rw [restrictTo,decide_eq_true bad]

def faithfulAt (q : Polynomial ℕ) (p : W) (S : Finset W) :=
  ∀ c : W, c.length≤p.length^3 → restrictTo p c S=folded q p c

theorem faithful_iff (h : Contract q) (no : p∉Shore.Q) (S : Finset W) :
    faithfulAt q p S ↔ ¬fits p S := by
  constructor
  · rintro g ⟨c,l,t⟩
    have drop := g c l
    rw [from_code (show agrees p c S.toList from ⟨l,t⟩),on_bad h no l] at drop
    exact nonunit (drop ▸ words.1)
  intro bad c l
  have g : ¬passAll p c S := fun t => bad ⟨c,l,to_list.mp t⟩
  rw [on_bad h no l,restrictTo,decide_eq_true g]

theorem minimal (h : Contract q) (no : p∉Shore.Q) (core : Core p T) (sub : S⊆T) :
    faithfulAt q p S ↔ S=T := by
  rw [faithful_iff h no]
  exact ⟨fun bad => le_antisymm (show S≤T from sub)
    (Classical.byContradiction fun missing => bad (core.face S ⟨sub,missing⟩)),
    fun eq => eq.symm ▸ core.whole⟩

theorem faces (core : Core p T) {A : W → W} (a : chooses A) (x : W) (u : x∈T)
    (S : Finset W) (sub : S⊆T) :
    let c := Feedback.Native.print A p (T.erase x).toList
    restrictTo p c S=normal (decide (x∈S)) := by
  obtain ⟨l,fail⟩ := one_missing core a x u
  by_cases k : x∈S
  · rw [decide_eq_true k]
    exact retained ((fail _ u).mpr rfl) k
  rw [decide_eq_false k]
  refine from_code ⟨l,fun y v => ?_⟩
  have m := Finset.mem_toList.mp v
  exact Classical.byContradiction fun bad => k (((fail y (sub m)).mp bad) ▸ m)

theorem normalize {f : W → W} (law : Aliases.faithful p f) (S : Finset W) (c : W) :
    restrictTo p c (S.image f)=restrictTo p c S := by
  have eq : passAll p c (S.image f) ↔ passAll p c S := by
    simp only [passAll,Finset.forall_mem_image,(law _).2 c]
  rw [restrictTo,restrictTo,propext eq]

end
end KnotRoundTrip.Next.Saturation.Drop

