import CubeHeadAgreement

/-! Quotient only by observations of the original short candidates.
The comparison quantifies over all strings of the specified length
bound. No syntactic circuit promise or core is supplied to the reader. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity BarrierRoundTrip Feedback.Native FinalWeave.Cube
open scoped Classical
noncomputable section
variable {p x y z c : W} {T : Finset W}

def same (p x y : W) := ∀ d : W, d.length≤p.length^3 → (demand p d x ↔ demand p d y)
def allows (p x c : W) := c.length≤p.length^3 ∧
  ∀ r : W, r.length=Shore.width p → ¬demand p c r → same p x r
def mandatory (p x : W) := ∀ T, Core p T → ∃ r∈T, same p x r
def gives (F : W → W) := ∀ p x, (∃ c, allows p x c) → allows p x (F (pair p x))

theorem refl (p x : W) : same p x x := fun _ _ => Iff.rfl
theorem reverse (h : same p x y) : same p y x := fun _ a => (h _ a).symm
theorem compose (h : same p x y) (k : same p y z) : same p x z :=
  fun _ a => (h _ a).trans (k _ a)
theorem lift (h : Aliases.eqRow p x y) : same p x y := fun _ _ => (h.2 _).symm

theorem unique (g : Core p T) (a : x∈T) (b : y∈T) (e : same p x y) : x=y := by
  by_contra ne
  obtain ⟨c,l,ok⟩ := g.face _ (Finset.erase_ssubset a)
  refine g.whole ⟨c,l,fun z u => ?_⟩
  by_cases eq : z=x
  · subst z
    exact (e c l).mpr (ok y (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨Ne.symm ne,b⟩)))
  exact ok z (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨eq,Finset.mem_toList.mp u⟩))

theorem hit (g : Core p T) (a : allows p x c) :
    ∃! r, r∈T ∧ same p x r := by
  have missed : ∃ r∈T, ¬demand p c r := by
    by_contra! ok
    exact g.whole ⟨_,a.1,fun r m => ok r (Finset.mem_toList.mp m)⟩
  obtain ⟨r,k,v⟩ := missed
  have law := a.2 r (g.typed _ k) v
  exact ⟨r,⟨k,law⟩,fun y h => unique g h.1 k (compose (reverse h.2) law)⟩

theorem face (g : Core p T) (a : allows p x c) (k : x∈T) :
    agrees p c (T.erase x).toList ∧ ¬demand p c x := by
  have legal : agrees p c (T.erase x).toList := by
    refine ⟨a.1,fun r t => ?_⟩
    obtain ⟨ne,v⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp t)
    exact Classical.byContradiction fun b => ne (unique g k v (a.2 _ (g.typed _ v) b)).symm
  refine ⟨legal,fun h => g.whole ⟨c,a.1,fun r v => ?_⟩⟩
  by_cases e : r=x
  · exact e.symm ▸ h
  exact legal.2 r (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨e,Finset.mem_toList.mp v⟩))

theorem exact (p x : W) : mandatory p x ↔ ∃ c, allows p x c := by
  constructor
  · intro must
    obtain ⟨D,all⟩ := pool (Shore.width p)
    let B := D.filter (fun r => ¬same p x r)
    have existsFit : fits p B := by
      by_contra none
      have typed : ∀ r∈B, r.length=Shore.width p :=
        fun r v => (all r).mp (Finset.mem_filter.mp v).1
      obtain ⟨T,u,g⟩ := CoastlineQ.Own.Cube.inside_core typed none
      obtain ⟨y,k,h⟩ := must _ g
      exact (Finset.mem_filter.mp (u k)).2 h
    obtain ⟨c,l,k⟩ := existsFit
    refine ⟨c,l,fun r s v => Classical.byContradiction fun n => ?_⟩
    exact v (k r (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨(all r).mpr s,n⟩)))
  rintro ⟨c,l⟩ T g
  obtain ⟨r,⟨k,h⟩,_⟩ := hit g l
  exact ⟨r,k,h⟩

theorem all_rows (valid : p∈Shore.dom) (a : allows p x c) (yes : demand p c x) :
    Coast.Eligible Shore.dom Shore.body Shore.width p c ∧ p∈Shore.Q := by
  have g : Coast.Good Shore.body Shore.width p c := fun r len =>
    Classical.byContradiction fun no => no ((a.2 _ len no _ a.1).mp yes)
  exact ⟨⟨valid,a.1,g⟩,(Shore.original _).mpr ⟨valid,c,a.1,g⟩⟩

end
end KnotRoundTrip.Next.Saturation.Semantic
