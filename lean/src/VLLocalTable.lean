import VLLocalRules

/-!
At most one representative is needed per report. Selecting these
representatives is an existence argument. Checking a proposed table
only needs raw words, their signatures, and local terminal checks.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open PNP.TriangleSimulation
open LivePairs (Query yes view)
open Inventory (domain positive member on defect missed wrong)
variable {k L : ℕ} {u v : Query} {T : Finset Query}

def alphabet : List Probe → Finset Letter
  | [] => {[]}
  | c::cs => ((Finset.range c.size) ×ˢ alphabet cs).image (fun z => z.1::z.2)
def capacity (k : ℕ) := ((inventory k).map Probe.size).prod

theorem alphabet_size (cs : List Probe) :
    (alphabet cs).card ≤ (cs.map Probe.size).prod := by
  induction cs with
  | nil => simp [alphabet]
  | cons c cs ih =>
    simp only [alphabet,List.map_cons,List.prod_cons]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_left _ ih

theorem coordinate (k : ℕ) (u : Query) : view k u ∈ alphabet (inventory k) := by
  let z := Complexity.pair u.1 u.2
  have recs (cs : List Probe) : cs.map (fun c => c.answer z) ∈ alphabet cs := by
    induction cs with
    | nil => simp [alphabet]
    | cons c cs ih =>
      have bound : c.answer z < c.size :=
        (apex c.table.op (radius c.degree z) (initial c.table.seed z)).isLt
      rw [alphabet,List.map_cons]
      exact Finset.mem_image.mpr ⟨(c.answer z,_),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr bound,ih⟩,rfl⟩
  exact recs _

structure Plan (k L : ℕ) (T : Finset Query) : Prop where
  contained : T⊆domain L
  distinct : Set.InjOn (view k) ↑T
  localRows : ∀ a∈T, usable a
  arcs : ∀ a∈T, 0<height a → ∀ b, ∃ c∈T, view k c=view k (next a b) ∧ height c<height a

theorem Plan.limit (p : Plan k L T) : T.card≤capacity k := by
  have sub : T.image (view k)⊆alphabet (inventory k) := by
    intro a mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact coordinate _ _
  rw [← Finset.card_image_of_injOn p.distinct]
  exact (Finset.card_le_card sub).trans (alphabet_size _)

def below (T : Finset Query) (a : Query) := T.filter (fun b => height b≤height a)

theorem strictly {a b : Query} (mem : a∈T) (lt : height b<height a) :
    (below T b).card < (below T a).card := by
  apply Finset.card_lt_card
  refine ⟨fun i h => ?_,fun bad => ?_⟩
  · obtain ⟨z,h⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨z,h.trans lt.le⟩
  · exact (not_le.mpr lt) ((Finset.mem_filter.mp
      (bad (Finset.mem_filter.mpr ⟨mem,le_rfl⟩))).2)

def negatives (L : ℕ) := (domain L).filter (fun a => ¬yes a)

theorem negative : u∈negatives L ↔ u∈domain L ∧ ¬yes u := Finset.mem_filter

theorem choose_rows (k L : ℕ) :
    ∃ T : Finset Query, Plan k L T ∧ T⊆negatives L ∧
      ∀ u∈negatives L, ∃ v∈T, view k v=view k u ∧ height v≤height u := by
  let B := negatives L
  let S := B.image (view k)
  have one (t : ↥S) :
      ∃ v∈B, view k v=t.val ∧ ∀ u∈B, view k u=t.val → height v≤height u := by
    let V := B.filter (fun u => view k u=t.val)
    have choice : V.Nonempty := by
      obtain ⟨u,h,e⟩ := Finset.mem_image.mp t.property
      exact ⟨u,Finset.mem_filter.mpr ⟨h,e⟩⟩
    obtain ⟨u,a,h⟩ := Finset.exists_min_image V height choice
    obtain ⟨mem,label⟩ := Finset.mem_filter.mp a
    exact ⟨u,mem,label,fun j b e => h j (Finset.mem_filter.mpr ⟨b,e⟩)⟩
  choose f hf using one
  let T := Finset.univ.image f
  have sub : T⊆negatives L := by
    intro u a
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp a
    exact (hf t).1
  have unique : Set.InjOn (view k) ↑T := by
    intro u a v b e
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp b
    rw [(hf s).2.1,(hf t).2.1] at e
    exact congrArg f (Subtype.ext e)
  have lookup (u : Query) (a : u∈negatives L) :
      ∃ v∈T, view k v=view k u ∧ height v≤height u := by
    let t : ↥S := ⟨_,Finset.mem_image.mpr ⟨u,a,rfl⟩⟩
    exact ⟨f t,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,(hf t).2.1,(hf t).2.2 u a rfl⟩
  refine ⟨T,⟨fun _ h => (negative.mp (sub h)).1,unique,
    fun _ h => local_no (negative.mp (sub h)).2,?_⟩,sub,lookup⟩
  intro u a h b
  obtain ⟨mem,no⟩ := negative.mp (sub a)
  obtain ⟨v,y,z,l⟩ := lookup (next u b) (negative.mpr ⟨inside mem h b,mt (parent b) no⟩)
  exact ⟨v,y,z,by have := down h b;omega⟩

/-- p and w are supplied once, irrespective of how many local rows
    are reached or how many times a row is reused. -/
def Seal (k L : ℕ) (T : Finset Query) (p : Query) (w : List Bool) :=
  Plan k L T ∧ p∈domain L ∧ Follow.Ext p w ∧ ∃ a∈T, view k a=view k p

theorem exhibit (gap : 0<defect k L) :
    ∃ T p w, Seal k L T p w := by
  obtain ⟨u,a⟩ := Finset.card_pos.mp gap
  obtain ⟨mem,no,p,b,e⟩ := wrong.mp a
  obtain ⟨p0,w,c⟩ := on.mp b
  obtain ⟨T,h,_,find⟩ := choose_rows k L
  obtain ⟨v,y,z,_⟩ := find u (negative.mpr ⟨mem,no⟩)
  exact ⟨T,p,w,h,p0,c,v,y,z.trans e⟩

end
end VerifierLift.Local
