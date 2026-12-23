import ShoreSelf

/-! A necessary property of every actual late self packet of a
putative correct Q decider. Here all candidates are allowed byte
strings, exactly as in Q. Intrinsic rows refer to the old worker. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}
open PNPBlueprint.FixedAlternation
open Coast (Contract Request Linked)
open CoastlineQ (Original)
variable {A : TM j} {pad : ℕ} {p : Bits} {R : Bits → Bits}

open Finset
def holds (p c : Bits) (S : Finset Bits) := ∀ r∈S, rawTest p c r=[true]
def fits (p : Bits) (S : Finset Bits) := ∃ c : Bits, c.length≤p.length^3 ∧ holds p c S

structure Obstruction (p : Bits) (S : Finset Bits) : Prop where
  rows : ∀ r∈S, r.length=width p
  size : Coast.Native.limit p.length<S.card
  missing : ∀ T⊆S, fits p T ↔ T≠S

def all_fit (p : Bits) :=
  ∀ S : Finset Bits, S.card≤Coast.Native.limit p.length → fits p S

theorem arbitrary (r : real A pad) (n : 1024≤(page A pad).length) :
    all_fit (page A pad) := by
  intro S k
  obtain ⟨C,p,t⟩ := one_sided r n S k
  exact ⟨_,p,t⟩

theorem universal (n : ℕ) : ∃ T : Finset Bits, ∀ r : Bits, r∈T ↔ r.length=n :=
  ⟨_,Coast.Native.words_iff n⟩

theorem no_joint {p : Bits} (v : p∈dom) (e : p∉Q)
    {T : Finset Bits} (u : ∀ r : Bits, r∈T ↔ r.length=width p) (k : fits p T) : False := by
  obtain ⟨c,l,h⟩ := k
  have f : Coast.Good body width p c := fun row a =>
    (applies p c row).mpr ⟨v,h row ((u row).mpr a)⟩
  exact (mt (original p).mpr e) ⟨v,c,l,f⟩

theorem minimal {p : Bits} (v : p∈dom) (e : p∉Q) (a : all_fit p) :
    ∃ S, Obstruction p S := by
  obtain ⟨T,cols⟩ := universal (width p)
  let C := T.powerset.filter fun s => ¬fits p s
  have t : T∈C := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),no_joint v e cols⟩
  obtain ⟨S,q,m⟩ := exists_min_image C Finset.card ⟨_,t⟩
  obtain ⟨v,u⟩ := mem_filter.mp q
  have k := mem_powerset.mp v
  refine ⟨S,fun _ h => (cols _).mp (k h),
    lt_of_not_ge (fun l => u (a S l)),fun s l => ⟨fun h a => u (a ▸ h),fun a => ?_⟩⟩
  by_contra e
  have y : s∈C := mem_filter.mpr ⟨mem_powerset.mpr (l.trans k),e⟩
  exact a (Finset.eq_of_subset_of_card_le l (m s y))

theorem obstructed (r : real A pad) (n : 1024≤(page A pad).length) :
    ∃ S, Obstruction (page A pad) S :=
  minimal (p:=page A pad) (uniformCompactDomain_own A pad) (no r) (arbitrary r n)

theorem facets {S : Finset Bits} (t : Obstruction p S) :
    ∃ F : ↥S → Bits, Function.Injective F ∧
      ∀ j, (F j).length≤p.length^3 ∧ ∀ r∈S, rawTest p (F j) r=[true] ↔ r≠j.val := by
  have point (j : ↥S) : ∃ c : Bits, c.length≤p.length^3 ∧
      ∀ r∈S, rawTest p c r=[true] ↔ r≠j.val := by
    have e : S.erase j.val≠S :=
      fun f => notMem_erase j.val S (by rw [f];exact j.2)
    obtain ⟨c,h,k⟩ := (t.missing _ (erase_subset _ _)).mpr e
    have fail : rawTest p c j.val≠[true] := by
      intro f
      have v : fits p S := by
        refine ⟨c,h,fun r a => ?_⟩
        by_cases l : r=j.val
        · rwa [l]
        exact k _ (mem_erase.mpr ⟨l,a⟩)
      exact (t.missing _ (Finset.Subset.refl _)).mp v rfl
    exact ⟨c,h,fun r m => ⟨fun u e => fail (e ▸ u),fun l => k _ (mem_erase.mpr ⟨l,m⟩)⟩⟩
  choose F v q using point
  refine ⟨F,fun a b e => ?_,fun j => ⟨v j,q j⟩⟩
  apply Subtype.ext
  by_contra g
  have f := (q b _ a.2).mpr g
  rw [←e] at f;exact (q a _ a.2).mp f rfl

theorem cofinal {U : ℕ → ℕ} {a : ℕ} (d : A.DecidesInTime Q U) (t : BigO U (·^a)) :
    ∃ H, ∀ pad≥H, real A pad ∧ 1024≤(page A pad).length := by
  obtain ⟨_,b,l⟩ := native_ownMutableCompiler_certificate A U d t
  refine ⟨max b (2^1024),fun pad s => ⟨l pad (by omega),?_⟩⟩
  have u : 1024<(selfPadded (nativePackedCompilerTM A) pad).length.size := by
    apply Nat.lt_size.mpr
    rw [selfPadded,List.length_append,List.length_replicate]
    exact (le_max_right _ _).trans (s.trans (Nat.le_add_left _ _))
  rw [page,selfPacket,pair_length,Nat.size_eq_bits_len]
  omega
end
end KnotRoundTrip.Next.Shore
