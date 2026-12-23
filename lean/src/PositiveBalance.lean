import PositiveCompile

/-! Count occupied internal slots, not assignments. A positive witness
can occupy several slots. Both coarse sides have exactly the same
accepted addresses AND the same external witness relation. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Thread (best ports allowed)
open Stars (W vertex live edge)
open Shores (span)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {x y h a : W}

theorem port_ok (b : compiled x y) (p : a ∈ ports x) (d s t : Bool) :
    vertex y (port d s t a) :=
  (b.2.1 _).mpr (by simp [port,allowed.mp p])

theorem formula (b : compiled x y) (top : best x h) (p : a ∈ ports x) (d s t : Bool) :
    live y (port d s t a) ↔ a≤h ∧ ((d && s && t)=true → a≠h) := by
  rw [b.2.2 _ (allowed.mp p),all_at_once top]
  exact ⟨fun v => ⟨v.1.2.2,fun on => (v.2 on).ne⟩,
    fun v => ⟨⟨allowed.mp p,top.1,v.1⟩,fun on => lt_of_le_of_ne v.1 (v.2 on)⟩⟩

theorem both_sides (b : compiled x y) (p : a ∈ ports x) (d s : Bool) :
    (∃ t, live y (port d s t a)) ↔ yes x a := by
  simp_rw [b.2.2 _ (allowed.mp p)]
  exact same_question _ _ _ _

theorem common_extension (b : compiled x y) (top : best x h) :
    (∀ d s, ∃ w, edge y (port d s false h) w) ∧
    (∃ w, edge y (port true false true h) w ∧
      (∀ i : Corner, Plain.routed y (port true false true h) i i w)) ∧
    (∀ w, ¬edge y (port true true true h) w) := by
  have p := allowed.mpr top.1.1
  refine ⟨fun d s => (formula b top p _ _ _).mpr ⟨le_rfl,by simp⟩,?_,?_⟩
  · obtain ⟨w,e⟩ := (formula b top p true false true).mpr ⟨le_rfl,by simp⟩
    exact ⟨w,e,fun i => (Plain.literal b.1 _ i i _).mpr ⟨rfl,e⟩⟩
  · exact fun w e => ((formula b top p _ _ _).mp ⟨w,e⟩).2 rfl rfl

def slots (x y : W) (d s : Bool) :=
  ((ports x) ×ˢ (Finset.univ : Finset Bool)).filter fun p =>
    live y (port d s p.2 p.1)

def supported (x : W) := (ports x).filter fun a => yes x a

theorem mem (b : compiled x y) (top : best x h) (a : W) (d s t : Bool) :
    (a,t) ∈ slots x y d s ↔
      a ∈ ports x ∧ a≤h ∧ ((d && s && t)=true → a≠h) := by
  simp only [slots,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true]
  exact and_congr_right fun p => formula b top p d s t

theorem duplicate (b : compiled x y) (d s : Bool) (ordinary : (d && s)=false) :
    slots x y d s = (supported x) ×ˢ (Finset.univ : Finset Bool) := by
  obtain ⟨h,top,_⟩ := Thread.max_unique x
  ext ⟨a,t⟩
  rw [mem b top,supported,Finset.mem_product,Finset.mem_filter,accepts top,ordinary]
  simp only [Bool.false_and,Bool.false_eq_true,false_implies,and_true,Finset.mem_univ]
  exact and_congr_right fun p => (and_iff_right (allowed.mp p)).symm

/-- Exactly the one live slot (h,1) on side 0 fails to find the
same-labelled partner on side 1. Side 1 still has the live slot (h,0). -/
theorem unmatched (b : compiled x y) (top : best x h) :
    slots x y true false = insert (h,true) (slots x y true true) ∧
    (h,true) ∉ slots x y true true ∧ (h,false) ∈ slots x y true true := by
  have p := allowed.mpr top.1.1
  refine ⟨?_,?_,?_⟩
  · ext ⟨a,t⟩
    rw [Finset.mem_insert,mem b top,mem b top]
    by_cases atH : a=h <;> cases t <;> simp [atH,p]
  · simp [mem b top]
  · simp [mem b top,p]

theorem sizes (b : compiled x y) :
    (slots x y true false).card=2*(supported x).card ∧
    (slots x y true true).card+1=2*(supported x).card ∧
    (∀ s, (slots x y false s).card=2*(supported x).card) := by
  have two (d s : Bool) (e : (d && s)=false) :
      (slots x y d s).card=2*(supported x).card := by
    rw [duplicate b d s e,Finset.card_product,Finset.card_univ,Fintype.card_bool,mul_comm]
  have left := two true false rfl
  obtain ⟨h,u,_⟩ := Thread.max_unique x
  have pair := unmatched b u
  refine ⟨left,?_,fun s => two false s rfl⟩
  rw [pair.1,Finset.card_insert_of_notMem pair.2.1] at left
  exact left

def charge (x y : W) (d : Bool) : TwistSeal.Rail :=
  fun s => Preset.oddBit (slots x y d s).card

theorem balance (b : compiled x y) :
    charge x y true=Together.face true ∧ charge x y false=Together.zero := by
  obtain ⟨l,r,c⟩ := sizes b
  constructor
  · funext s
    cases s
    · simp [charge,l,Preset.oddBit,Together.face]
    · change decide ((slots x y true true).card%2=1)=true
      apply decide_eq_true;omega
  · funext s
    simp [charge,c,Preset.oddBit,Together.zero]

/-- The existential OR over tags erases the imbalance completely. -/
theorem visible_set (b : compiled x y) (d s : Bool) :
    ((ports x).filter fun a => ∃ t, live y (port d s t a))=supported x := by
  ext a
  simp only [supported,Finset.mem_filter]
  exact and_congr_right fun p => both_sides b p d s

end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.formula
#print axioms BarrierRoundTrip.Positive.both_sides
#print axioms BarrierRoundTrip.Positive.common_extension
#print axioms BarrierRoundTrip.Positive.unmatched
#print axioms BarrierRoundTrip.Positive.sizes
#print axioms BarrierRoundTrip.Positive.balance
#print axioms BarrierRoundTrip.Positive.visible_set
