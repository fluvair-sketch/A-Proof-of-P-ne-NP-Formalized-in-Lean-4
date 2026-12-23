import OrderIso

/-! Although one real fiber has split, the highest native ticket is
literally identical in both panels. The correct truth value at *every*
address threshold and the K15 input at the peak are identical too. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (best candidate)
open Shores (span side payload)
open scoped Classical
noncomputable section
variable {z a : W}

theorem opened (h : on z) : Guard.first (code false z) := by
  obtain ⟨b,v,t⟩ := (entire true z).mpr h
  have e : b 0=b 2 := ((NameSwap.evaluated _ _ _ _).mp ((semantics _ _ _).mp v.2).1).1.2
  exact (NameSwap.first_total (exact _ _)).mpr ⟨reflect false b,(translation _ _ _).mpr v.2,
    by simp [reflect,flipAt,e,t]⟩

theorem fixed_high {r : W} (h : Spot.wire (payload (tag false r))=true) :
    tag true r=tag false r := by
  rw [read] at h
  have q : lamp r=true := h
  simp [tag,q]

theorem same_best (h : on z) (p : best (code false z) a) :
    best (code true z) a ∧ Spot.wire (payload a)=true ∧ carry true a=a ∧
    ThreeSAT.Witness (code false z) (payload a) ∧ ThreeSAT.Witness (code true z) (payload a) := by
  have m := (NameSwap.yes z).mpr ⟨_,h.2.2⟩
  have o := (answers false z).mpr m
  have r := (Thread.answer p).2.mpr o
  have y : ThreeSAT.Witness (code false z) (payload a) := r
  have firstBit : Assignment.get (payload a) 0=true := by
    by_contra e
    obtain ⟨w,t,u⟩ := opened h
    exact not_lt_of_ge ((p.2 _ (Shape.accepted t)).trans (low_address p.1
      (Bool.eq_false_iff.mpr e))) (Guard.higher t u)
  have l : Assignment.get (payload a) 0=Spot.wire (payload a) := (labels false y).2
  have q := l.symm.trans firstBit
  have code0 : carry true a=a := by
    let t := a.drop 5
    have e : a=tag false t := exact_tag p.1 ((Thread.answer p).1.mpr o)
    rw [e] at q ⊢
    rw [restored,fixed_high q]
  have f : best (code true z) (carry true a) := maximal p
  rw [code0] at f
  exact ⟨f,q,code0,y,(Thread.answer f).2.mpr ((answers true z).mpr m)⟩

theorem threshold {x b : W} (top : best x b) (u : W) :
    Positive.yes x u ↔ u.length=span x ∧ u≤b := by
  constructor
  · rintro ⟨v,h,c,m⟩;exact ⟨h,m.trans (top.2 _ c)⟩
  exact fun ⟨h,e⟩ => ⟨b,h,top.1,e⟩

theorem all_inputs (h : on z) :
    ∀ u, Positive.yes (code false z) u ↔ Positive.yes (code true z) u := by
  obtain ⟨a,b,_⟩ := Thread.max_unique (code false z)
  intro u
  rw [threshold b,threshold (same_best h b).1,span,span,len,len]

theorem same_K15 (h : on z) (p : best (code false z) a) :
    (¬∃ v, k15 (payload a) v) ∧ move (payload a)=payload a := by
  have s := (same_best h p).2.1
  rw [copy_ok,move,s,ite_eq_left rfl]
  exact ⟨by decide,rfl⟩

end
end KnotRoundTrip.Next.Spot.Ordered
