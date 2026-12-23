import CubeCenter

/-! Choose a visible part of a reservoir on one and the same native page.
The other codes remain real, short, one-failure codes. For the visible
formula, even a long and adaptively chosen suffix tests only its length
on those codes and the centre. No private input is assumed. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity Complexity.SAT CoastlineQ.Own.Port PNP.Replay
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section
variable {E F r h : ℕ} (b : Board F) (ι : Slot E ↪ Slot F)
variable {q : PNP.Transfer.Reader}

def panel : Board E where
  page := b.page
  valid := b.valid
  codes := b.codes ∘ ι
  base := b.base
  site := b.site ∘ ι
  row := b.row ∘ ι
  short := fun _ => b.short _
  formed := fun _ => b.formed _
  single := fun _ => b.single _
  sites := b.sites.comp ι.injective
  distinct := b.distinct.comp ι.injective
  width := fun _ => b.width _
  exactRow := fun _ => b.exactRow _

def seen (ι : Slot E ↪ Slot F) := Finset.univ.image ι
def rest (ι : Slot E ↪ Slot F) := Finset.univ \ seen ι

theorem sizes (ι : Slot E ↪ Slot F) :
    (seen ι).card=2^E ∧ (rest ι).card=2^F-2^E := by
  have a : (seen ι).card=2^E := by
    rw [seen,Finset.card_image_of_injective _ ι.injective,Finset.card_univ]
    exact Fintype.card_fin _
  exact ⟨a,by
    rw [rest,Finset.card_sdiff_of_subset (Finset.subset_univ _),a]
    simp only [Finset.card_univ,Slot,Fintype.card_fin]⟩

def blank (b : Board E) (z : W) :=
  z.length=b.base.length ∧ ∀ i, z[b.site i]?=some true

theorem flat (b : Board E) : blank b b.base := ⟨rfl,fun _ => (b.single _).2.2.1⟩

theorem blind {i : Slot F} (h : i∈rest ι) : blank (panel b ι) (b.codes i).encode := by
  refine ⟨(b.single i).1,fun j => ?_⟩
  have k : b.site (ι j)≠b.site i := by
    intro eq
    exact (Finset.mem_sdiff.mp h).2
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,b.sites eq⟩)
  exact ((b.single i).2.2.2 _ k).trans (b.single (ι j)).2.2.1

theorem invisible (b : Board E) {z : W} (quiet : blank b z) (v : W) :
    Live b.commonCNF.encode (z++v) ↔
      b.base.length+v.length≤b.commonCNF.encode.length+1 := by
  constructor
  · rintro ⟨w,g,l⟩
    have x := l.length_le.trans (ThreeSAT.witness_length_le _ _ g)
    rwa [List.length_append,quiet.1] at x
  intro size
  have g : CNF.eval (z++v) b.commonCNF=true := by
    apply (Fill.semantics b b.label b.depth _).mpr
    intro k _
    left
    have lim := (List.getElem?_eq_some_iff.mp (quiet.2 k)).choose
    rw [Assignment.get,List.getElem?_append_left lim,quiet.2 k]
    rfl
  exact ⟨_,⟨⟨_,rfl,by rwa [List.length_append,quiet.1],g⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr b.legal.1⟩,List.prefix_refl _⟩

theorem silent (sol : Fill.solvesAll q) {i : Slot F} (outside : i∈rest ι) (v : W) :
    q.answers (panel b ι).commonCNF.encode ((b.codes i).encode++v)=
      q.answers (panel b ι).commonCNF.encode (b.base++v) := by
  let c := panel b ι
  apply Bool.eq_iff_iff.mpr
  exact (sol c c.label c.depth _).trans
    ((invisible c (blind b ι outside) v).trans
      ((invisible c (flat c) v).symm.trans (sol c c.label c.depth _).symm))

theorem prune (sol : Fill.solvesAll q) (d : Dialogue Bool r h)
    (legal : Legal q.answers (panel b ι).commonCNF.encode d) :
    ∃ u : Dialogue Bool r 0,
      u.call b.base=d.call b.base ∧
      ∀ i∈rest ι, u.call (b.codes i).encode=d.call (b.codes i).encode := by
  induction d with
  | stop ans => exact ⟨.stop ans,rfl,fun _ _ => rfl⟩
  | read k next ih =>
    choose v center others using fun a => ih a (legal a)
    exact ⟨.read k v,center b.base[k]?,fun i e => others ((b.codes i).encode[k]?) i e⟩
  | ask f next ih =>
    obtain ⟨⟨v,read⟩,law⟩ := legal
    obtain ⟨u,a,p⟩ := ih (f b.base) (law _)
    refine ⟨u,a,fun i hi => ?_⟩
    have eq : f (b.codes i).encode=f b.base :=
      (read _).trans ((silent b ι sol hi v).trans (read _).symm)
    change u.call (b.codes i).encode=(next (f (b.codes i).encode)).call (b.codes i).encode
    rw [eq]
    exact p i hi

end
end KnotRoundTrip.Next.Saturation
