import ConeSpectrum

/-! An intrinsic deterministic first loss for an ordered finite
family. It is the same row for every code attaining the longest
correct prefix. No candidate or running-time premise is built into
the choice of order. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Finset
open scoped Classical
noncomputable section
variable {p r s t c : Bits} {U V S : Finset Bits} {g : Bits → ℕ}

def prior (U : Finset Bits) (g : Bits → ℕ) (r : Bits) := U.filter fun t => g t<g r
def through (U : Finset Bits) (g : Bits → ℕ) (r : Bits) := U.filter fun t => g t≤g r
structure First (p : Bits) (U : Finset Bits) (g : Bits → ℕ) (r : Bits) : Prop where
  member : r∈U
  fits_before : fits p (prior U g r)
  fails : ¬fits p (through U g r)

def faithful (U : Finset Bits) (g : Bits → ℕ) :=
  ∀ r∈U, ∀ s∈U, g r=g s → r=s

theorem necessary (x : First p U g r) (e : faithful U g) (l : S⊆through U g r)
    (b : ¬fits p S) : r∈S := by
  by_contra n
  apply b
  refine Cone.small x.fits_before ?_
  intro i t
  obtain ⟨u,h⟩ := mem_filter.mp (l t)
  exact mem_filter.mpr ⟨u,lt_of_le_of_ne h (fun k => n (e i u r x.member k ▸ t))⟩

theorem earliest (x : First p U g r) (l : s∈U) (b : ¬fits p (through U g s)) :
    g r≤g s := by
  by_contra! n
  apply b
  refine Cone.small x.fits_before ?_
  intro i q
  obtain ⟨a,b⟩ := mem_filter.mp q
  exact mem_filter.mpr ⟨a,lt_of_le_of_lt b n⟩

theorem unique (x : First p U g r) (e : faithful U g) (y : First p U g s) : s=r :=
  e _ y.member _ x.member (le_antisymm (earliest y x.member x.fails) (earliest x y.member y.fails))

theorem pick (b : ¬fits p U) (e : faithful U g) : ∃! r, First p U g r := by
  have ne (T) (q : ¬fits p T) : T.Nonempty := by
    by_contra! h
    exact q (h.symm ▸ (show fits p ∅ from ⟨[],Nat.zero_le _,by simp [holds]⟩))
  let A := U.filter fun x => ¬fits p (through U g x)
  have live : A.Nonempty := by
    obtain ⟨y,v,t⟩ := exists_max_image U g (ne _ b)
    exact ⟨y,mem_filter.mpr ⟨v,fun z =>
      b (Cone.small z (fun i j => mem_filter.mpr ⟨j,t _ j⟩))⟩⟩
  obtain ⟨r,m,w⟩ := exists_min_image A g live
  obtain ⟨u,f⟩ := mem_filter.mp m
  have t : fits p (prior U g r) := by
    by_contra p
    obtain ⟨s,l,v⟩ := exists_max_image _ g (ne _ p)
    obtain ⟨d,h⟩ := mem_filter.mp l
    exact (not_le.mpr h) (w s (mem_filter.mpr ⟨d,fun z => p (Cone.small z
      (fun i j => mem_filter.mpr ⟨(mem_filter.mp j).1,v i j⟩))⟩))
  have h : First p U g r := ⟨u,t,f⟩
  exact ⟨r,h,fun _ => unique h e⟩

theorem add_one (x : First p U g r) (e : faithful U g) :
    through U g r=insert r (prior U g r) := by
  ext i
  simp only [through,prior,mem_filter,mem_insert]
  constructor
  · rintro ⟨h,t⟩
    exact (lt_or_eq_of_le t).elim (fun l => .inr ⟨h,l⟩) (fun q => .inl (e _ h _ x.member q))
  rintro (rfl|⟨h,t⟩)
  · exact ⟨x.member,le_rfl⟩
  exact ⟨h,t.le⟩
def contender (p : Bits) (U : Finset Bits) (g : Bits → ℕ) (r c : Bits) :=
  c.length≤p.length^3 ∧ holds p c (prior U g r)
theorem common (x : First p U g r) (e : faithful U g) :
    (∃ c, contender p U g r c) ∧
    ∀ c, contender p U g r c → rawTest p c r≠[true] := by
  refine ⟨x.fits_before,?_⟩
  rintro c ⟨b,h⟩ a
  apply x.fails
  rw [add_one x e]
  refine ⟨c,b,fun i t => ?_⟩
  rcases mem_insert.mp t with rfl|l
  · exact a
  exact h i l

end
end KnotRoundTrip.Next.Shore.Pivot
