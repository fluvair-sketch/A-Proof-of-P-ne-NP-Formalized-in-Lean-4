import OwnStrictProbeRead

/-! With a legitimate center, no unanswered variant can be inferred
by default. Every early success has already charged its address on
the same center path, regardless of the center's own return time. -/
namespace CoastlineQ.Own.Needle
open Finset
open scoped Classical
noncomputable section

variable {σ Y : Type} {P : Probe σ Y} {D : Finset ℕ} {code : ℕ → Bits}
    {baseline : Bits} {loc : ℕ → ℕ} {target : ℕ → Y} {y : Y}
    (data : Family D code baseline loc)
    (hit : ∀ i∈D, ∃ t, P.answer (code i) t=some (target i))
    (center : ∃ t, P.answer baseline t=some y)
    (different : ∀ i∈D, target i≠y)

include data center different

/-- The variant computation may even fail to terminate on inputs
outside the set of successes counted by this inequality. -/
theorem strict_used (t : ℕ) :
    (D.filter (fun i => P.answer (code i) t=some (target i))).card≤
      (P.used baseline t ∩ D.image loc).card := by
  apply le_trans _ (relevant data (Subset.refl D) (P.used baseline t))
  apply card_le_card
  intro i m
  obtain ⟨p,ans⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨p,mandatory data p center ans (different i p)⟩

theorem strict_success (t : ℕ) :
    (D.filter (fun i => P.answer (code i) t=some (target i))).card≤t :=
  (strict_used data center different t).trans
    ((card_le_card inter_subset_left).trans (P.size _ _))

theorem strict_error (t : ℕ) :
    D.card-t≤(D.filter (fun i => P.answer (code i) t≠some (target i))).card := by
  have all := card_filter_add_card_filter_not (s:=D)
    (p:=fun i => P.answer (code i) t=some (target i))
  have h := strict_success data center different t
  change D.card-t≤(D.filter fun i => ¬P.answer (code i) t=some (target i)).card
  omega

include hit

/-- The actual first-read times on the common path are all distinct.
The slot attached to a variant costs a real read on that variant. -/
theorem strict_order :
    ∃ slot : ℕ → ℕ, Set.InjOn slot (↑D : Set ℕ) ∧
      ∀ i∈D, FirstRead P baseline (code i) (loc i) (slot i) := by
  have choice (i : ℕ) : ∃ b, i∈D → FirstRead P baseline (code i) (loc i) b := by
    by_cases mem : i∈D
    · obtain ⟨u,first⟩ := strict_reads data hit center different mem
      exact ⟨u,fun _ => first⟩
    exact ⟨0,fun p => (mem p).elim⟩
  choose slot used using choice
  refine ⟨slot,?_,used⟩
  intro i hi j hj eq
  apply data.inj hi hj
  have left := (used i hi).address.1
  rw [eq] at left
  exact left.symm.trans (used j hj).address.1

theorem strict_center : D.card≤P.depth baseline := by
  obtain ⟨slot,inj,read⟩ := strict_order data hit center different
  have sub : D.image slot⊆range (P.depth baseline) := by
    intro u m
    obtain ⟨i,p,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (read i p).before.1
  have h := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at h

theorem strict_tail (t : ℕ) :
    D.card≤t+(D.filter (fun i => t<P.depth (code i))).card := by
  have slow := strict_error data center different t
  have sub : D.filter (fun i => P.answer (code i) t≠some (target i))⊆
      D.filter (fun i => t<P.depth (code i)) := by
    intro i m
    obtain ⟨mem,late⟩ := mem_filter.mp m
    obtain ⟨u,ret⟩ := hit i mem
    exact mem_filter.mpr ⟨mem,lt_of_not_ge (fun l => late (P.frozen (P.exact ret).2.1 l))⟩
  have bound := slow.trans (card_le_card sub)
  omega

theorem strict_worst (nonempty : D.Nonempty) : ∃ i∈D, D.card≤P.depth (code i) := by
  have pos := card_pos.mpr nonempty
  have wait := strict_tail data hit center different (D.card-1)
  obtain ⟨i,m⟩ := card_pos.mp (show 0<(D.filter fun i => D.card-1<P.depth (code i)).card by omega)
  obtain ⟨legal,price⟩ := mem_filter.mp m
  exact ⟨i,legal,by omega⟩

/-- The uniform average is at least (|D|+1)/2 for nonempty D.
The center itself contributes no term to the sum. -/
theorem strict_average :
    D.card*(D.card+1)≤2*(∑ i∈D, P.depth (code i)) := by
  by_cases empty : D.card=0
  · rw [empty,zero_mul]; exact Nat.zero_le _
  let cost := fun i => P.depth (code i)
  have all : (∑ _t∈range D.card, D.card)≤
      ∑ t∈range D.card, (t+(D.filter fun i => t<cost i).card) :=
    sum_le_sum (fun t _ => strict_tail data hit center different t)
  rw [sum_const,card_range,Nat.nsmul_eq_mul,sum_add_distrib] at all
  have charge : (∑ t∈range D.card, (D.filter fun i => t<cost i).card)≤
      ∑ i∈D, cost i := by
    have eq (t : ℕ) : (D.filter fun i => t<cost i).card=
        ∑ i∈D, if t<cost i then 1 else 0 := by rw [sum_boole,Nat.cast_id]
    simp_rw [eq]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_boole,Nat.cast_id]
    have sub : (range D.card).filter (fun t => t<cost i)⊆range (cost i) :=
      fun _ m => mem_range.mpr (mem_filter.mp m).2
    exact (card_le_card sub).trans_eq (card_range _)
  have bound := Nat.mul_le_mul_left 2 (all.trans (Nat.add_le_add_left charge _))
  rw [Nat.mul_add,Nat.mul_comm 2 (∑ i∈range D.card, i),sum_range_id_mul_two] at bound
  have eq : D.card*(D.card+1)+D.card*(D.card-1)=2*(D.card*D.card) := by
    rw [←Nat.mul_add,show D.card+1+(D.card-1)=D.card+D.card by omega,Nat.mul_add,two_mul]
  change D.card*(D.card+1)≤2*(∑ i∈D, cost i)
  omega

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.strict_success
#print axioms CoastlineQ.Own.Needle.strict_order
#print axioms CoastlineQ.Own.Needle.strict_center
#print axioms CoastlineQ.Own.Needle.strict_worst
#print axioms CoastlineQ.Own.Needle.strict_average
