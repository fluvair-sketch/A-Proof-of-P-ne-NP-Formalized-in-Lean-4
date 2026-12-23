import Track

/-! # Taking one limit of whole alternating histories

We do not take a different subsequence for each time or each sign. Every
finite approximation below has one formula and ONE verifying word. The
negative representative of the same report is not assumed to have that
formula. The original source h need not be the landing point z.
-/
namespace Orbit
open PNP LivePairs LiveFork FixedTests OnePoint Track Filter Topology
open scoped Classical
noncomputable section

def Close (k : ℕ) (q : Query) (z : Point) := ∀ j ≤ k, profile q j = z j

def Landing (h z : Point) : Prop := ∀ k m : ℕ,
  ∃ (n : ℕ) (q : Query) (t : Thread n) (p : Query), m ≤ n ∧ yes q ∧
    t.x = q.1 ∧ q.2 <+: t.w ∧ Close k q h ∧ ¬ yes p ∧ Close k p z ∧
    ∀ i, q.2.length ≤ t.time i ∧ Close k (t.parent i) z

theorem transport {h : Point} (hard : Exceptional h) : ∃ z, Landing h z := by
  choose q t p alive hx pre neg near seen using (fun i => nearby hard i i)
  obtain ⟨U,tail⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have fixed (j : ℕ) : ∃ b ∈ Set.range (entry j), ∀ᶠ i in U, profile (p i) j = b := by
    apply (Ultrafilter.eventually_exists_mem_iff (f:=U)
      (P:=fun b i => profile (p i) j = b) (OnePoint.finite j)).mp
    exact Eventually.of_forall (fun i => ⟨_,⟨p i,rfl⟩,rfl⟩)
  choose z _ hz using fixed
  refine ⟨z,fun k m => ?_⟩
  have coherent : ∀ᶠ i in U, ∀ j ∈ Finset.range (k+1), profile (p i) j = z j :=
    (eventually_all_finset _).mpr (fun j _ => hz j)
  obtain ⟨n,hn,good⟩ := (((eventually_ge_atTop (max k m)).filter_mono tail).and coherent).exists
  have kn := (le_max_left k m).trans hn
  have mn := (le_max_right k m).trans hn
  have matchP : Close k (p n) z := fun j le => good j (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  refine ⟨n,q n,t n,p n,mn,alive n,hx n,pre n,fun j le => near n j (le.trans kn),
    neg n,matchP,fun i => ⟨(seen n i).1,?_⟩⟩
  intro j le
  exact ((entry_eq j _ _).mpr (lower (le.trans kn) (seen n i).2)).trans (matchP j le)

/-- The cylinder definition gives closure, not just an isolated row. -/
theorem close_side {z : Point} (S : Set Query) (h : ∀ k, ∃ q ∈ S, Close k q z) : z ∈ side S := by
  choose q mem eq using h
  have lim : Tendsto (fun k => profile (q k)) atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq
      ((eventually_ge_atTop j).mono fun i le => eq i j le)
  exact mem_closure_of_tendsto lim (Eventually.of_forall fun k => ⟨_,mem k,rfl⟩)

theorem both_bits {n : ℕ} (t : Thread n) (hn : 1 ≤ n) (b : Bool) : ∃ i, t.bit i = b := by
  let j : Fin n := ⟨0,hn⟩
  have diff := t.changes j
  by_cases h : t.bit j.castSucc = b
  · exact ⟨_,h⟩
  · exact ⟨j.succ,(by decide : ∀ a b c : Bool, a ≠ c → a ≠ b → b = c)
      _ _ _ h diff⟩

theorem triple {h z : Point} (land : Landing h z) : Switch z ∧ Exceptional z := by
  have forced (b : Bool) : z ∈ side (parents b) := by
    apply close_side
    intro k
    obtain ⟨n,_,t,_,size,_,_,_,_,_,_,same⟩ := land k 1
    obtain ⟨i,eq⟩ := both_bits t size b
    have hi : Forced (t.parent i) (t.bit i) := t.forced i
    exact ⟨t.parent i,eq ▸ hi,(same i).2⟩
  have inc : parents false ⊆ OnePoint.pos := fun _ f => positive f
  refine ⟨⟨forced false,forced true⟩,closure_mono (Set.image_mono inc) (forced false),?_⟩
  apply close_side
  intro k
  obtain ⟨_,_,_,p,_,_,_,_,_,hp,near,_⟩ := land k 0
  exact ⟨p,hp,near⟩

theorem source_live {h z : Point} (land : Landing h z) : h ∈ side OnePoint.pos := by
  apply close_side
  intro k
  obtain ⟨_,q,_,_,_,a,_,_,near,_⟩ := land k 0
  exact ⟨q,a,near⟩

theorem iff_single : ArithmeticTransfer.SourceTransfer ↔ ∃ h z, Landing h z := by
  constructor
  · intro src
    obtain ⟨h,hard⟩ := one_point.mp src
    exact ⟨h,transport hard⟩
  · rintro ⟨_,z,land⟩
    exact one_point.mpr ⟨z,(triple land).2⟩

theorem three_closures : ArithmeticTransfer.SourceTransfer ↔ ∃ z, Switch z ∧ Exceptional z := by
  constructor
  · intro src
    obtain ⟨_,z,land⟩ := iff_single.mp src
    exact ⟨z,triple land⟩
  · rintro ⟨z,_,hard⟩
    exact one_point.mpr ⟨z,hard⟩
end
end Orbit
