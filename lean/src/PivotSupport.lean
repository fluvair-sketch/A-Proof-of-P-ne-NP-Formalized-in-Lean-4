import PivotTime

/-! The first row is simultaneously the last vertex of every
nontrivial induced class contained in its prefix. Isolating one
room for it does not assert that the unrestricted cycle survives. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Finset
open scoped Classical
noncomputable section
variable {p r s t c : Bits} {U V S : Finset Bits} {g : Bits → ℕ}

theorem membership (x : First p U g r) (e : faithful U g) (l : S⊆through U g r)
    (h : Shore.H p S n) : r∈S := necessary x e l (fun k => Cone.flat k _ h)
theorem top (x : First p U g r) (e : faithful U g) :
    r∈through U g r ∧ r∉prior U g r ∧
    (∀ T⊆prior U g r, ∀ n, ¬Shore.H p T n) ∧
    (∀ T⊆through U g r, ∀ n, Shore.H p T n → r∈T) := by
  refine ⟨mem_filter.mpr ⟨x.member,le_rfl⟩,fun k => lt_irrefl _ (mem_filter.mp k).2,
    fun T l => Cone.flat (Cone.small x.fits_before l),?_⟩
  exact fun _ t _ v => membership x e t v

theorem obstruction (x : First p U g r) (e : faithful U g) (l : Cone.subset p U)
    (v : all_fit p) (b : 1024≤p.length) :
    ∃ S⊆through U g r, Obstruction p S ∧ r∈S ∧ Shore.H p S (S.card-2) ∧
    ∃ F : ↥S → Bits, Function.Injective F ∧
      ∀ j, (F j).length≤p.length^3 ∧ ∀ y∈S, rawTest p (F j) y=[true] ↔ y≠j.val := by
  let A := through U g r
  let bad := A.powerset.filter fun T => ¬fits p T
  have a : A∈bad := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),x.fails⟩
  obtain ⟨S,t,min⟩ := exists_min_image bad Finset.card ⟨A,a⟩
  obtain ⟨q,h⟩ := mem_filter.mp t
  have k : S⊆A := mem_powerset.mp q
  have z : Obstruction p S := by
    refine ⟨fun _ y => l _ (mem_filter.mp (k y)).1,lt_of_not_ge (fun u => h (v _ u)),?_⟩
    intro T g
    refine ⟨fun f y => h (y ▸ f),fun n => ?_⟩
    by_contra p
    exact n (eq_of_subset_of_card_le g (min T (mem_filter.mpr
      ⟨mem_powerset.mpr (g.trans k),p⟩)))
  have high : 2≤S.card := by
    have y := z.size
    have d := Nat.le_sqrt.mpr (show 32*32≤p.length from b)
    have t := Nat.mul_le_mul b d
    unfold Coast.Native.limit at y;omega
  exact ⟨S,k,z,necessary x e k h,class_of_minimal z high,facets z⟩

theorem no_silent {P : CoastlineQ.Quant.Packet} (F : Verdict.Rule P.D.toTM) (p : Bits) :
    ¬Cut.ghost P F 0 (true::true::p) := by
  rintro ⟨_,_,_,_,_,d,_⟩
  have k : Coast.Native.readNatField (true::true::p) 0 2=3 := rfl
  unfold Coast.Native.decodeTrialBits at d
  split at d
  · cases d
  dsimp only at d
  rw [k] at d;cases d
theorem attach {P : CoastlineQ.Quant.Packet} {F : Verdict.Rule P.D.toTM} {a : Bits}
    (e : Cone.subset p U) (v : a∈U) (g : Cone.silent p a) (k : ¬Cut.ghost P F 0 a)
    (h : Cut.ghost P F 0 r) :
    a∈prior U (rank p P F) r ∧ ∀ n, ¬Shore.H p (through U (rank p P F) r) n := by
  have l : weight P F a<weight P F r := by
    have m := timed.mp h
    rw [weight,ite_eq_right k];exact lt_trans Nat.zero_lt_one m
  have u := ordered (e a v) l
  exact ⟨mem_filter.mpr ⟨v,u⟩,Cone.vanish (mem_filter.mpr ⟨v,u.le⟩) g⟩
theorem coned {P : CoastlineQ.Quant.Packet} {F : Verdict.Rule P.D.toTM}
    (q : Cone.subset p U) (u : Cone.tip p∈U) (h : Cut.ghost P F 0 r) :
    ∀ n, ¬Shore.H p (through U (rank p P F) r) n := by
  have t : ¬Cut.ghost P F 0 (Cone.tip p) := by unfold Cone.tip;apply no_silent
  exact (attach q u (Cone.apex p).2 t h).2

end
end KnotRoundTrip.Next.Shore.Pivot
