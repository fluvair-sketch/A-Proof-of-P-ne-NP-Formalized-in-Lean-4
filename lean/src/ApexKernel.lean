import ApexDynamic
import ClockKernel

/-! Run the actual K15 fold on the diagonal and its old mate.
Here the off-diagonal bit is semantic occupancy of a specific
internal slot. Reading it does not decide that occupancy for free. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical ContinuousMap
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def address (h x y : Bool) := (h=true → x=false) ∧ (h=true → y=false)
def external (p q : Bool) (z : Bits) (s h x y l : Bool) :=
  ∃ t, observes p q z s t h x y l

theorem same_output (g : Overall.clean z) :
    external p q z s h x y l ↔ address h x y := by
  constructor
  · rintro ⟨t,k⟩
    have v := (factor.mp k).2
    exact ⟨v.1,v.2.1⟩
  intro v
  exact ⟨false,factor.mpr ⟨g,v.1,v.2,fun _ _ _ _ e => (Bool.false_ne_true e).elim⟩⟩

def occupiedBit (p q : Bool) (z : Bits) (s t h x y l : Bool) :=
  decide (observes p q z s t h x y l)
def light (p q : Bool) (z : Bits) (s t h x y l : Bool) :=
  Timing.read (Timing.block true (occupiedBit p q z s t h x y l))
def parity (p q : Bool) (z : Bits) (h x y l : Bool) :=
  (light p q z false false h x y l ^^ light p q z false true h x y l) ^^
    (light p q z true false h x y l ^^ light p q z true true h x y l)

theorem dark : light p q z s t h x y l=true ↔ ¬observes p q z s t h x y l := by
  rw [light,Timing.fold,occupiedBit]
  by_cases e : observes p q z s t h x y l <;> simp [e]
theorem highest (g : Overall.clean z) :
    observes p q z s true true false false true ↔ canFill p q z s := by
  rw [point g,factor,required]
  grind
theorem reads_top (g : Overall.clean z) :
    light p q z s true true false false true=true ↔ ¬canFill p q z s :=
  dark.trans (not_congr (highest g))
theorem lower (e : ¬(h=true ∧ x=false ∧ y=false ∧ l=true)) :
    light p q z s true h x y l=light p q z s false h x y l := by
  apply Bool.eq_iff_iff.mpr
  rw [dark,dark,factor,factor,required,required];grind
theorem base (g : Overall.clean z) : light p q z s false true false false true=false := by
  rw [Bool.eq_false_iff,ne_eq,dark,factor,required];grind

theorem raw_parity (g : Overall.clean z) :
    parity p q z h x y l=true ↔
      h=true ∧ x=false ∧ y=false ∧ l=true ∧ p=q ∧ ¬Tandem.test z := by
  by_cases v : h=true ∧ x=false ∧ y=false ∧ l=true
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := v
    rw [parity,base g,base g,Bool.false_xor,Bool.false_xor]
    have left := reads_top (p:=p) (q:=q) (s:=false) g
    have right := reads_top (p:=p) (q:=q) (s:=true) g
    rw [point g] at left right
    cases p <;> cases q <;> simp_all
  rw [parity,lower (s:=false) v,lower (s:=true) v]
  simp;grind

theorem exact (g : Overall.clean z) :
    parity p q z true false false true=true ↔
      ¬Nonempty (↥(sectionAt p q z false) ≃ₕ ↥(sectionAt p q z true)) := by
  rw [raw_parity g]
  constructor
  · rintro ⟨_,_,_,_,rfl,h⟩ ⟨f⟩
    have t := f.contractibleSpace_iff
    change canFill p p z false ↔ canFill p p z true at t
    rw [point g,point g] at t
    cases p <;> simp_all
  intro v
  have e : mode z=true := by
    apply decide_eq_true
    intro t
    have r : mode z=false := decide_eq_false (fun m => m t)
    have k : sectionAt p q z false=sectionAt p q z true := by
      rw [ray g,ray g,r]
      ext y
      simp only [link,Set.mem_ofPred_eq,support,actual,face,Bool.false_eq_true,false_implies]
    rw [k] at v
    exact v ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  have u : p=q := by
    by_contra k
    have w (s) : selected p q s=false := by
      cases p <;> cases q <;> cases s <;> simp_all [selected]
    have v₀ : sectionAt p q z false=sectionAt p q z true := by rw [ray g,ray g,w,w]
    rw [v₀] at v
    exact v ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  exact ⟨rfl,rfl,rfl,rfl,u,of_decide_eq_true e⟩

end
end KnotRoundTrip.Next.Shore.Apex.Gate
