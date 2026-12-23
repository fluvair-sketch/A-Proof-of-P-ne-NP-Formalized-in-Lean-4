import OwnCubeSharedData

/-! Fix the prescribed positions and the two positions per candidate in
    one union. Duplicates and positions outside the word cost no extra bits. -/
namespace CoastlineQ.Own.Cube.Shared
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open Coast.Native (words words_iff)
open FinalWeave.Cube (Core)
open scoped Classical
noncomputable section
variable {k : ℕ}

private theorem retain (s : W) (I : Finset ℕ) (C : Finset W) (u v : W → ℕ) :
    ∃ V : Finset W, V⊆words s.length ∧ s∈V ∧ 2^(s.length-I.card-2*C.card)≤V.card ∧
      (∀ w∈V, ∀ i∈I, w[i]?=s[i]?) ∧
      ∀ w∈V, ∀ c∈C, s[u c]?=w[u c]? ∧ s[v c]?=w[v c]? := by
  let atCode := fun c => ({u c,v c} : Finset ℕ)
  let J := C.biUnion atCode
  have cap : J.card≤C.card*2 :=
    Finset.card_biUnion_le_card_mul C atCode 2 (fun _ _ => Finset.card_le_two)
  have room := Finset.card_union_le I J
  obtain ⟨D,sub,count,pins⟩ := Free.fix s (I∪J)
  have keep (w) (hw : w∈insert s D) (i) (hi : i∈I∪J) : w[i]?=s[i]? := by
    rcases Finset.mem_insert.mp hw with rfl|m
    · rfl
    exact pins w m i hi
  refine ⟨insert s D,Finset.insert_subset ((words_iff _ _).mpr rfl) sub,
    Finset.mem_insert_self ..,?_,fun w hw i hi => keep w hw i (Finset.mem_union_left _ hi),?_⟩
  · apply le_trans _ (count.trans (Finset.card_le_card (Finset.subset_insert ..)))
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro w hw c hc
  have both (i) (hi : i∈atCode c) : s[i]?=w[i]? :=
    (keep w hw i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,hc,hi⟩))).symm
  exact ⟨both _ (Finset.mem_insert_self ..),both _ (by simp [atCode])⟩

private theorem assemble (A : TM k) (speed : fast A) (norm : Reset.marked A)
    (budget : ℕ → ℕ → Prop)
    (slack : ∃ K, ∀ M≥K, ∀ l, budget M l → l+Pinned.fee A M≤M^3) :
    ∃ N, ∀ n≥N, Stage A n budget := by
  obtain ⟨N,ready⟩ := Quarter.ready A speed
  obtain ⟨H,positive⟩ := DonorHead.large A
  obtain ⟨K,gap⟩ := slack
  refine ⟨max N (max H K),fun n large => ?_⟩
  obtain ⟨big,all⟩ := ready n ((le_max_left ..).trans large)
  have pos (x : Qualified A) (bound : n≤(Shore.page A x.val).length) : 0<x.val :=
    positive x (show H≤(Shore.page A x.val).length by omega)
  refine ⟨all,fun s hs x page T core => ?_⟩
  let M := (Cylinder.code A s).length
  have len := (words_iff n s).mp hs
  have size : n≤M := by
    unfold M
    rw [Cylinder.size,len]
    exact Nat.le_add_left ..
  have bound : n≤(Shore.page A x.val).length := by rw [page];exact size
  have actualCore : Core (Shore.page A x.val) T := by rw [page];exact core
  have price (c : W) (ok : budget M c.length) : c.length+Pinned.fee A M≤M^3 :=
    gap M (by omega) _ ok
  have select (c : W) : ∃ (r : W) (u v : ℕ), budget M c.length → r∈T ∧
      ∀ j, 0<j → Migrate.Same A x.val j → Migrate.Matches A x.val j u v →
        ¬demand (Shore.page A j) c r := by
    by_cases ok : budget M c.length
    · have fee := price c ok
      unfold M at fee
      rw [←page] at fee
      obtain ⟨r,inside,u,v,near⟩ :=
        Pinned.near A norm x.property (pos x bound) (big.trans bound) actualCore fee
      exact ⟨r,u,v,fun _ => ⟨inside,near⟩⟩
    exact ⟨[],0,0,fun h => (ok h).elim⟩
  choose row u v works using select
  refine ⟨row,fun I C paid => ?_⟩
  obtain ⟨V,sub,center,count,fixed,pins⟩ := retain s I C u v
  rw [len] at sub count
  have actual (w : W) (hw : w∈V) :
      ∃ y : Qualified A, 0<y.val ∧ Shore.page A y.val=Cylinder.code A w ∧
        Migrate.Same A x.val y.val := by
    obtain ⟨y,there⟩ := all w (sub hw)
    have same := Hull.same A page there (len.trans ((words_iff _ _).mp (sub hw)).symm)
    exact ⟨y,pos y (bound.trans_eq same),there,same⟩
  refine ⟨V,page,core,sub,center,count,fixed,fun c hc => (works c (paid c hc)).1,actual,?_⟩
  intro w hw c hc
  obtain ⟨y,active,there,same⟩ := actual w hw
  have sizeEq := len.trans ((words_iff _ _).mp (sub hw)).symm
  have keep := pins w hw c hc
  obtain ⟨inside,near⟩ := works c (paid c hc)
  have miss := near y.val active same
    ⟨Hull.agrees A page there sizeEq keep.1,Hull.agrees A page there sizeEq keep.2⟩
  exact checked (x:=x) (y:=y) page there same (core.typed _ inside)
    ((Nat.le_add_right ..).trans (price c (paid c hc))) miss

theorem shared (A : TM k) (speed : fast A) (norm : Reset.marked A) :
    ∃ N, ∀ n≥N, Stage A n (fun M l => l+Pinned.fee A M≤M^3) :=
  assemble A speed norm _ ⟨0,fun _ _ _ h => h⟩

theorem fraction (A : TM k) (speed : fast A) (norm : Reset.marked A)
    (q : ℕ) (pos : 0<q) :
    ∃ N, ∀ n≥N, Stage A n (fun M l => q*l≤(q-1)*M^3) :=
  assemble A speed norm _ (Pinned.slack A q pos)

end
end CoastlineQ.Own.Cube.Shared
#print axioms CoastlineQ.Own.Cube.Shared.shared
#print axioms CoastlineQ.Own.Cube.Shared.fraction
