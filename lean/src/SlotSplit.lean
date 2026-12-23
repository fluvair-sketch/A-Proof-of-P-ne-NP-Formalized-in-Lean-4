import SlotChains

/-! Lose exactly one edge and keep its parallel mate. This determines
a genuine free summand in the cycle module over the integers, not
only a difference of dimensions after reduction modulo two. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section

structure Dropped (E D : Slots) (h : W) : Prop where
  all : E=insert (h,true) D
  absent : (h,true)∉D
  present : (h,false)∈D

variable {E D : Slots} {h : W}

theorem Dropped.inc (p : Dropped E D h) : D⊆E := p.all ▸ Finset.subset_insert _ _
theorem Dropped.full (p : Dropped E D h) : h∈double E :=
  twice.mpr ⟨p.inc p.present,by rw [p.all];simp⟩
theorem Dropped.diff (p : Dropped E D h) : h∉double D := fun u => p.absent (twice.mp u).2
theorem Dropped.other (p : Dropped E D h) {a : W} (q : a≠h) (b : Bool) :
    (a,b)∈E ↔ (a,b)∈D := by simp [p.all,q]
theorem Dropped.bases (p : Dropped E D h) : double E=insert h (double D) := by
  ext a;by_cases q : a=h
  · subst a;exact iff_of_true p.full (mem_insert_self _ _)
  simp only [mem_insert,q,false_or,twice,p.other q]

theorem Dropped.rank (p : Dropped E D h) : beta E=beta D+1 := by
  rw [betti,betti,p.bases,card_insert_of_notMem p.diff]

theorem Dropped.all_shapes (p : Dropped E D h) :
    arcs E h = oval ∧ arcs D h=upper ∧ ∀ a, a≠h → arcs E a=arcs D a := by
  refine ⟨oval_at p.full,plain_at p.present p.absent,?_⟩
  intro a q
  ext z
  simp only [arcs,Set.mem_ofPred_eq,p.other q]

theorem Dropped.obstruction (p : Dropped E D h) (a : W) :
    ¬sweep (arcs E a) (arcs D a) ↔ a=h := by
  obtain ⟨l,r,k⟩ := p.all_shapes
  by_cases q : a=h
  · rw [q,l,r];exact iff_of_true impossible rfl
  rw [k _ q];exact iff_of_false (not_not.mpr (diagonal _)) q

variable (R : Type) [CommRing R]

def strip (p : Dropped E D h) (v : cycles R E) : cycles R D := by
  refine ⟨fun t => if t.1=h then 0 else v.val t,?_,?_⟩
  · rintro ⟨a,b⟩ q
    change (if a=h then _ else _)=_
    split
    · rfl
    rename_i n
    exact v.property.1 _ (mt (p.other n b).mp q)
  intro a
  by_cases g : a=h <;> simp [g,v.property.2]

def fill (p : Dropped E D h) (v : R × cycles R D) : cycles R E := by
  refine ⟨fun t => if t.1=h then (if t.2 then -v.1 else v.1) else v.2.val t,?_,?_⟩
  · rintro ⟨a,b⟩ q
    have n : a≠h := by
      rintro rfl;cases b
      · exact q (twice.mp p.full).1
      exact q (twice.mp p.full).2
    simp only [ite_eq_right n]
    exact v.2.property.1 _ (fun l => q (p.inc l))
  intro a
  by_cases g : a=h <;> simp [g,v.2.property.2]

def splitCycle (p : Dropped E D h) : cycles R E ≃ₗ[R] R × cycles R D where
  toFun v := (v.val (h,false),strip R p v)
  invFun := fill R p
  map_add' v u := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    funext x
    by_cases q : x.1=h <;> simp [strip,q]
  map_smul' c v := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    funext x
    by_cases q : x.1=h <;> simp [strip,q]
  left_inv := by
    intro v
    apply Subtype.ext
    funext x
    obtain ⟨a,b⟩ := x
    by_cases q : a=h
    · subst a
      have t := eq_neg_of_add_eq_zero_right (v.property.2 h)
      cases b <;> simp [fill,t]
    simp [fill,strip,q]
  right_inv := by
    rintro ⟨r,v⟩
    apply Prod.ext
    · simp [fill]
    apply Subtype.ext
    funext x
    obtain ⟨a,b⟩ := x
    by_cases q : a=h
    · subst a
      have n := v.property.1 _ p.absent
      have m : v.val (h,false)=0 := by simpa only [n,add_zero] using v.property.2 h
      cases b <;> simp [strip,n,m]
    simp [strip,fill,q]

end
end KnotRoundTrip.Next.SlotSpace
