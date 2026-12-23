import TwinPush

/-! Exact multiplicities of the two-sided lift, computed in the
original variable-length address system. A true source ticket has
two destinations. The all-zero fallback has only one. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Thread (candidate best Built Public marks)
open Register (Gate origin)
open TwistWord (positive)
open Stars (W)
open Shores (payload span)
open scoped Classical
noncomputable section
variable {D : Gate} {m a : W} {g : W → W}

def copies (D : Gate) (m : W) (i : Bool) :=
  (positive (centre m) D).image (promote m i)
def zeroSet (D : Gate) (m : W) : Finset W :=
  if D (centre m) (origin (centre m)) then {origin (text m false)} else ∅
def fallback (D : Gate) (m : W) := if D (centre m) (origin (centre m)) then 1 else 0
def num (D : Gate) (m : W) := (positive (centre m) D).card

theorem back (h : a∈positive (centre m) D) (i : Bool) :
    restoreTicket m (promote m i a)=a :=
  recover (good h).2 (ThreeSAT.witness_length_le _ _ (good h).1) i

theorem copy_size (D : Gate) (m : W) (i : Bool) : (copies D m i).card=num D m := by
  rw [copies,num]
  refine card_image_iff.mpr ?_
  intro a ha b hb e
  exact (back ha i).symm.trans ((congrArg (restoreTicket m) e).trans (back hb i))

theorem copy_spec (D : Gate) (m a : W) (i : Bool) : a∈copies D m i ↔ copy D m a i := by
  rw [copies,mem_image]
  constructor
  · rintro ⟨v,t,rfl⟩
    rw [copy,back t];exact ⟨t,rfl⟩
  exact fun ⟨t,e⟩ => ⟨_,t,e⟩

theorem side {i : Bool} (h : a∈copies D m i) :
    Assignment.get (payload a) 0=i ∧ Shores.side a=true ∧ candidate (text m i) a := by
  obtain ⟨w,t,rfl⟩ := mem_image.mp h
  exact ⟨branch m w i,rfl,promoted (good t).1 _⟩
theorem different_sides (D : Gate) (m : W) :
    Disjoint (copies D m false) (copies D m true) :=
  disjoint_left.mpr fun _ l r => Bool.false_ne_true ((side l).1.symm.trans (side r).1)

theorem excluded (h : a∈copies D m true) : ¬candidate (text m false) a := by
  have t := side h
  intro c
  apply fixed m
  have ne : a≠Shores.repeated (text m false) false := by
    intro e;have u := t.2.1
    rw [e,Shores.repeated_side] at u;contradiction
  exact ⟨_,(c.2.resolve_left ne).2,t.1⟩

theorem zero_mem : a∈zeroSet D m ↔ a = origin (text m false) ∧
    D (centre m) (origin (centre m))=true := by
  unfold zeroSet;split <;> simp_all

theorem common_zero (m : W) (i : Bool) :
    origin (text m false) = origin (text m i) := by
  simp only [origin,Shores.repeated,span,length]

theorem separate_zero (D : Gate) (m : W) (i : Bool) :
    Disjoint (zeroSet D m) (copies D m i) := by
  refine disjoint_left.mpr fun a v w => ?_
  have z := (side w).2.1
  rw [(zero_mem.mp v).1,origin,Shores.repeated_side] at z;contradiction

theorem size_zero (D : Gate) (m : W) : (zeroSet D m).card=fallback D m := by
  unfold zeroSet fallback;split <;> simp_all

theorem passes (D : Gate) (m a : W) :
    joint D m a=true ↔ a∈zeroSet D m ∨ a∈copies D m false ∨ a∈copies D m true := by
  rw [joint,decide_eq_true_iff,zero_mem,copy_spec,copy_spec]

theorem positive_left (D : Gate) (m : W) :
    Reverse.firstSet (Center.atCenter (joint D) m) (text m false)=zeroSet D m ∪ copies D m false := by
  ext a
  rw [Reverse.first_mem,Reverse.selected,Center.atCenter,passes,mem_union]
  constructor
  · rintro ⟨v|v|v,c⟩
    · exact .inl v
    · exact .inr v
    exact (excluded v c).elim
  rintro (v|v)
  · exact ⟨.inl v,by rw [(zero_mem.mp v).1];exact Thread.fallback _⟩
  exact ⟨.inr (.inl v),(side v).2.2⟩

theorem positive_right (D : Gate) (m : W) :
    Reverse.firstSet (Center.atCenter (joint D) m) (text m true)=
      zeroSet D m ∪ (copies D m false ∪ copies D m true) := by
  ext a
  rw [Reverse.first_mem,Reverse.selected,Center.atCenter,passes,mem_union,mem_union]
  apply and_iff_left_of_imp
  rintro (v|v|v)
  · rw [(zero_mem.mp v).1,common_zero m true];exact Thread.fallback _
  · exact candidates (side v).2.2
  exact (side v).2.2

theorem counts (D : Gate) (m : W) :
    let A := Center.atCenter (joint D) m
    (Reverse.firstSet A (text m false)).card=fallback D m+num D m ∧
    (Reverse.firstSet A (text m true)).card=fallback D m+2*num D m := by
  dsimp only
  rw [positive_left,positive_right,card_union_of_disjoint (separate_zero _ _ false),
    card_union_of_disjoint (disjoint_union_right.mpr ⟨separate_zero _ _ _,separate_zero _ _ _⟩),
    card_union_of_disjoint (different_sides _ _),size_zero,copy_size,copy_size,two_mul]
  exact ⟨rfl,rfl⟩

theorem measure (b : ∀ x, Built x (g x)) (s : ∀ x, Plain.sound x (g x) (D x)) (m : W) :
    Center.observed g (joint D) m (text m false)+1=2*(fallback D m+num D m) ∧
    Center.observed g (joint D) m (text m true)+1=2*(fallback D m+2*num D m) := by
  have l := (Center.charge b (safe b s) (arm m false)).2
  have r := (Center.charge b (safe b s) (arm m true)).2
  rw [(counts D m).1] at l
  rw [(counts D m).2] at r
  exact ⟨l,r⟩
end
end KnotRoundTrip.Next.Twin
