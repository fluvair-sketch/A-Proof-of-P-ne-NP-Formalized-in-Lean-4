import FWShoreRepair

/-! Sparsify a full derivation, not just one transition.  Select links
    supporting as many reachable labels as possible while spending at
    most six per label.  If a new label can be generated, its premises
    require at most six extra links.  The last ban costs one further link. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant NativeJoin
open Backward (view see)
open ShoreFeature (label)
open scoped Classical
noncomputable section
variable {P : Packet} {e : Features} {S T : Links} {z : Bits}

theorem pay_one (hit : z ∈ expand P e (least P S)) (len : z.length=width P.w) :
    ∃ p ∈ joins P e, ∀ T : Links, S ⊆ T → p∈T → z∈least P T := by
  obtain ⟨y,m,w,h⟩ := hit
  exact ⟨(y,z),joined.mpr ⟨w,len,h⟩,fun T sub a =>
    (respects_least P T (y,z) a).mp (grow sub m)⟩

private theorem pay_set (Q : Finset Bits) (len : ∀ x∈Q, x.length=width P.w) :
    ∃ B ⊆ joins P e, B.card ≤ Q.card ∧
      ∀ z∈Q, z∈expand P e (least P S) → z∈least P (S∪B) := by
  let U := Q.filter (fun z => z∈expand P e (least P S))
  have choices (x : ↥U) := pay_one (Finset.mem_filter.mp x.property).2
    (len x.val (Finset.mem_filter.mp x.property).1)
  choose f h using choices
  let B := U.attach.image f
  refine ⟨B,?_,?_,?_⟩
  · intro p m
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m
    exact (h x).1
  · apply le_trans Finset.card_image_le
    rw [Finset.card_attach]
    exact Finset.card_filter_le ..
  intro x yes old
  let y : ↥U := ⟨x,Finset.mem_filter.mpr ⟨yes,old⟩⟩
  exact (h y).2 _ Finset.subset_union_left
    (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_attach _ y)))

theorem pay_six (h : z∈FullStep P (expand P e (least P S))) :
    ∃ B ⊆ joins P e, B.card≤6 ∧ z∈least P (S∪B) := by
  change Generated P (expand P e (least P S)) z at h
  cases h with
  | seed r a ok dec dist =>
    exact ⟨∅,Finset.empty_subset _,by simp,closed _ _ (Generated.seed r a ok dec dist)⟩
  | step r t m a v ok dec active old =>
    let get : ↥(omittedPairs 2) → Bits := fun O =>
      let s := keepSelector O.val O.property
      query P.D P.w t m (fun i => extendAddr m a (s i)) (fun i => v (s i))
    let Q := (omittedPairs 2).attach.image get
    have valid (x) (inQ : x∈Q) : x.length=width P.w := by
      obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp inQ
      exact KnotRoundTrip.Next.Coast.Native.fixed _ _ _
    obtain ⟨B,sub,num,retain⟩ := pay_set (S:=S) (e:=e) Q valid
    refine ⟨B,sub,?_,closed _ _ (Generated.step r t m a v ok dec active ?_)⟩
    · apply num.trans
      apply le_trans Finset.card_image_le
      rw [Finset.card_attach,omittedPairs_count]
      decide
    rw [prior,testAllKeep_iff] at old ⊢
    intro O hi
    have u := old O hi
    dsimp only at u ⊢
    split
    · rename_i dist
      rw [ite_eq_left dist] at u
      exact (see P _ _ _ _ _).mpr (retain (get ⟨O,hi⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)) ((see P _ _ _ _ _).mp u))
    rfl

def reached (P : Packet) (e : Features) (S : Links) := labels P e (least P S)
def number (P : Packet) (e : Features) := (reached P e (joins P e)).card

theorem counted (_len : z.length=width P.w) :
    label e z ∈ reached P e S ↔ z ∈ expand P e (least P S) := by
  constructor
  · intro h
    obtain ⟨x,l,hx,t⟩ := (Finset.mem_filter.mp h).2
    exact ⟨x,hx,l,t⟩
  rintro ⟨x,hx,l,t⟩
  exact Finset.mem_filter.mpr ⟨word_iff.mpr (ShoreFeature.label_length ..),x,l,hx,t⟩

theorem inclusion (P : Packet) (e : Features) (sub : S ⊆ T) :
    reached P e S ⊆ reached P e T := by
  intro z h
  obtain ⟨m,x,l,hx,rfl⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨m,x,l,grow sub hx,rfl⟩

theorem supporting (P : Packet) (e : Features) :
    ∃ S ⊆ joins P e, S.card ≤ 6 * number P e ∧
      completed P e ⊆ expand P e (least P S) := by
  let good := (joins P e).powerset.filter (fun S => S.card ≤ 6*(reached P e S).card)
  have non : ∅ ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩
  obtain ⟨S,m,best⟩ := Finset.exists_max_image good (fun T => (reached P e T).card) ⟨∅,non⟩
  obtain ⟨mem,cost⟩ := Finset.mem_filter.mp m
  have sub := Finset.mem_powerset.mp mem
  refine ⟨S,sub,cost.trans (Nat.mul_le_mul_left 6 (Finset.card_le_card (inclusion P e sub))),
    below ?_ (common P e (least P S))⟩
  intro z hz
  by_contra absent
  obtain ⟨B,insideB,sixB,hit⟩ := pay_six hz
  have larger : (reached P e S).card < (reached P e (S∪B)).card := by
    apply Finset.card_lt_card
    refine ⟨inclusion P e Finset.subset_union_left,fun back => absent ?_⟩
    exact (counted (bounded P hz)).mp
      (back ((counted (bounded P hz)).mpr (contains hit (bounded P hz))))
  have bound := Finset.card_union_le S B
  exact larger.not_ge (best (S∪B) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.union_subset sub insideB),by omega⟩))

/-- Although the set of equal-label pairs can be enormous, it suffices
    to handle every group of 6L+1 pairs. Different groups may use different
    unpriced guards. L counts reached labels, not the shorter table. -/
theorem small_groups (P : Packet) (e : Features) :
    safe P (joins P e) ↔
    ∀ S ⊆ joins P e, S.card ≤ 6 * number P e + 1 → safe P S := by
  constructor
  · exact fun h _ sub _ => weaken sub h
  intro ok
  obtain ⟨S,inc,budget,all⟩ := supporting P e
  apply Set.disjoint_left.mpr
  intro z hz ban
  obtain ⟨p,hp,use⟩ := pay_one (all hz) (ban_width P ban)
  have cost : (insert p S).card ≤ 6 * number P e + 1 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right budget 1)
  exact Set.disjoint_left.mp (ok _ (Finset.insert_subset hp inc) cost)
    (use _ (Finset.subset_insert ..) (Finset.mem_insert_self ..)) ban

theorem number_le (P : Packet) (e : Features) : number P e ≤ 2^e.length :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (words_bound _)

variable {j l : ℕ} {A : TM j}
theorem local_to_code (fee : priced A l e)
    (each : let P := Select.packet A l
      ∀ S ⊆ joins P e, S.card ≤ 6 * number P e + 1 → ∃ U, sound P S U) :
    Shore.page A l∈Shore.Q :=
  finished fee ((small_groups _ _).mpr fun S sub n => feasible.mpr (each S sub n))

theorem short_core (own : Shore.real A l) (fee : priced A l e) :
    let P := Select.packet A l
    ∃ S ⊆ joins P e, S.Nonempty ∧ S.card ≤ 6 * number P e + 1 ∧ critical P S := by
  intro P
  have no : ¬safe P (joins P e) := fun ok => Shore.no own (finished fee ok)
  rw [small_groups] at no
  push Not at no
  obtain ⟨T,sub,smallT,fail⟩ := no
  obtain ⟨S,inc,h⟩ := core fail
  have non : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun empty => h.1 (empty.symm ▸ natural own))
  exact ⟨S,inc.trans sub,non,(Finset.card_le_card inc).trans smallT,h⟩

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.pay_six
#print axioms FinalWeave.ShoreGuard.supporting
#print axioms FinalWeave.ShoreGuard.small_groups
#print axioms FinalWeave.ShoreGuard.local_to_code
#print axioms FinalWeave.ShoreGuard.short_core
