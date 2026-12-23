import OwnCubePreference

/-! The list of supports is in reverse chronological order. At each stage the
    same two programs operate on the same page. Only returned failures are
    added to the retained set, with no charge for a ring's input rows. -/
namespace CoastlineQ.Own.Cube
open KnotRoundTrip.Next Feedback.Native
open Port FinalWeave.Cube
open scoped Classical
noncomputable section

/-- An exact construction history, starting at the empty list. -/
inductive RingHistory (p : W) (A R : W → W) : Finset W → List (Finset W) → Prop
  | empty : RingHistory p A R ∅ []
  | add {U F} (past : RingHistory p A R U F)
      (law : Legal p U.toList (offer A p U.toList) (defend R p))
      (cycle : Feedback.Native.Ring (Shore.width p) (offer A p U.toList) (defend R p)) :
      RingHistory p A R (U ∪ cycle.failures) (cycle.failures :: F)

variable {E k : ℕ} {y : W} {A R : W → W} {S : Finset W} {F : List (Finset W)}

structure Rings (b : Board E) (A R : W → W) (k : ℕ) (S : Finset W) (F : List (Finset W)) :
    Prop where
  cap : S.card ≤ 2 * Shore.width b.page * k
  forced : S ⊆ forcedSet b.page
  len : F.length=k
  pairs : F.Pairwise Disjoint
  exactSet : ∀ z, z∈S ↔ ∃ Z∈F, z∈Z
  each : ∀ Z∈F, Z.Nonempty ∧ Z⊆S ∧
    ∃ U : Finset W, U⊆S ∧
      Legal b.page U.toList (offer A b.page U.toList) (defend R b.page) ∧
      ∃ cycle : Feedback.Native.Ring (Shore.width b.page)
          (offer A b.page U.toList) (defend R b.page),
        Twist cycle ∧ Z=cycle.failures
  history : RingHistory b.page A R S F
  pass : agrees b.page (Feedback.Native.print A b.page S.toList) S.toList
  fault : Fault b.page (Feedback.Native.print A b.page S.toList) (reply A R b.page S.toList)
  fresh : reply A R b.page S.toList ∈ forcedSet b.page
  outside : reply A R b.page S.toList ∉ S

variable {b : Board E}

theorem Rings.pick (h : Rings b A R k S F) (pos : 0<k) :
    ∃ U : Finset W, U⊆S ∧
      Legal b.page U.toList (offer A b.page U.toList) (defend R b.page) ∧
      ∃ cycle : Feedback.Native.Ring (Shore.width b.page)
          (offer A b.page U.toList) (defend R b.page),
        Twist cycle ∧ cycle.failures ∈ F ∧ cycle.failures⊆S ∧ cycle.failures.Nonempty := by
  obtain ⟨Z,m⟩ := List.length_pos_iff_exists_mem.mp (pos.trans_eq h.len.symm)
  obtain ⟨ne,sub,U,old,law,cycle,tw,rfl⟩ := h.each Z m
  exact ⟨U,old,law,cycle,tw,m,sub,ne⟩

theorem Rings.in_every_core (h : Rings b A R k S F) {T : Finset W} (core : Core b.page T) :
    S ⊆ T ∧ reply A R b.page S.toList ∈ T :=
  ⟨h.forced.trans (all_cores core),all_cores core h.fresh⟩

private theorem typed {p : W} (sub : S ⊆ forcedSet p) : widthOK p S.toList :=
  fun _ h => (member.mp (sub (Finset.mem_toList.mp h))).1

private theorem finish (side : Middle b y) (no : b.page ∉ Shore.Q) (fav : Prefers A)
    (audit : Crossing.contest R) (sub : S ⊆ forcedSet b.page) (low : S.card<2^E) :
    agrees b.page (Feedback.Native.print A b.page S.toList) S.toList ∧
    Fault b.page (Feedback.Native.print A b.page S.toList) (reply A R b.page S.toList) ∧
    reply A R b.page S.toList ∈ forcedSet b.page ∧ reply A R b.page S.toList ∉ S := by
  have room : ¬ forcedSet b.page ⊆ S.toList.toFinset := by
    rw [Finset.toList_toFinset]
    intro inc
    have bad := (mandatory_size b side).trans (Finset.card_le_card inc)
    omega
  simpa only [Finset.toList_toFinset] using respond b.valid no fav audit (typed sub) room

theorem rings (b : Board E) (side : Middle b y) (no : b.page ∉ Shore.Q)
    (a : chooses A) (fav : Prefers A) (audit : Crossing.contest R)
    (small : 2 * Shore.width b.page * k < 2^E) :
    ∃ S F, Rings b A R k S F := by
  induction k with
  | zero =>
    have sub : (∅ : Finset W) ⊆ forcedSet b.page := Finset.empty_subset _
    obtain ⟨pass,bad,hit,out⟩ := finish side no fav audit sub (by simp)
    exact ⟨∅,[],by simp,sub,rfl,by simp,by simp,by simp,.empty,pass,bad,hit,out⟩
  | succ k ih =>
    rw [Nat.mul_succ] at small
    obtain ⟨S,F,old⟩ := ih (by omega)
    have wide : 0<Shore.width b.page := by
      rw [Crossing.dim b.valid]
      unfold Coast.Native.trialBitLength
      omega
    have room : S.toList.toFinset.card+1 < 2^E := by
      rw [Finset.toList_toFinset]
      have := old.cap
      omega
    have law := moves b a audit no S.toList (typed old.forced) room
    obtain ⟨cycle⟩ := Feedback.Native.ring law
    have inside := in_core b.valid no fav audit (typed old.forced)
      (room.trans_le ((Nat.le_succ _).trans (mandatory_size b side))) cycle
    have fresh := cycle.avoids law
    rw [Finset.toList_toFinset] at fresh
    have inc : S ⊆ S ∪ cycle.failures := Finset.subset_union_left
    have sub : S ∪ cycle.failures ⊆ forcedSet b.page := Finset.union_subset old.forced inside
    have cap := (Finset.card_union_le S cycle.failures).trans (Nat.add_le_add old.cap cycle.bound.2.1)
    obtain ⟨pass,bad,hit,out⟩ := finish side no fav audit sub (cap.trans_lt small)
    refine ⟨S ∪ cycle.failures,cycle.failures :: F,by rw [Nat.mul_succ];exact cap,
      sub,by rw [List.length_cons,old.len],?_,?_,?_,.add old.history law cycle,pass,bad,hit,out⟩
    · exact List.pairwise_cons.mpr
        ⟨fun Z m => fresh.mono_right (old.each Z m).2.1,old.pairs⟩
    · intro z
      rw [Finset.mem_union,old.exactSet]
      constructor
      · rintro (⟨Z,m,hz⟩|hz)
        · exact ⟨Z,List.mem_cons_of_mem _ m,hz⟩
        exact ⟨_,List.mem_cons_self ..,hz⟩
      rintro ⟨Z,m,hz⟩
      rcases List.mem_cons.mp m with rfl|prior
      · exact Or.inr hz
      exact Or.inl ⟨Z,prior,hz⟩
    · intro Z m
      rcases List.mem_cons.mp m with rfl|prev
      · exact ⟨cycle.used.image _,Finset.subset_union_right,S,inc,law,cycle,twist cycle,rfl⟩
      obtain ⟨ne,part,U,saved,legal,v,tw,eq⟩ := old.each Z prev
      exact ⟨ne,part.trans inc,U,saved.trans inc,legal,v,tw,eq⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.rings
#print axioms CoastlineQ.Own.Cube.Rings.pick
#print axioms CoastlineQ.Own.Cube.Rings.in_every_core
