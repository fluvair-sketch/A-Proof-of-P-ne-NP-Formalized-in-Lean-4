import PanelSlots

/-! K15 is applied to semantic occupancy at each of the four ports. There is no assumption identifying a price sign with a crossing sign. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

open BarrierRoundTrip
open Apex.Gate (Profile count mask)
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s t h x y l : Bool}

def hits (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) : Profile :=
  fun t h x y l => decide (sees L H e s t h x y l)
theorem mask_eq (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    hits L H e s=mask (H e) s := by
  funext t h x y l
  apply Bool.eq_iff_iff.mpr
  rw [hits,decide_eq_true_eq,original,Apex.Gate.simple]

def charge (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :=
  count (hits L H e s)
theorem amount (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    charge L H e s=if H e && s then 19 else 20 := by
  rw [charge,mask_eq,Apex.Gate.count_mask]
def light (L : Layout n m) (H : Sheet n) (e : Test n) (s t h x y l : Bool) :=
  Timing.read (Timing.block true (hits L H e s t h x y l))
def parity (L : Layout n m) (H : Sheet n) (e : Test n) (h x y l : Bool) :=
  (light L H e false false h x y l ^^ light L H e false true h x y l) ^^
  (light L H e true false h x y l ^^ light L H e true true h x y l)
theorem detect (L : Layout n m) (H : Sheet n) (e : Test n) (h x y l : Bool) :
    parity L H e h x y l=(H e && h && !x && !y && l) := by
  simp only [parity,light,Timing.fold,mask_eq,mask]
  cases H e <;> cases h <;> cases x <;> cases y <;> cases l <;> rfl

def signal (L : Layout n m) (H : Sheet n) : Sheet n := fun e => parity L H e true false false true
theorem exact_signal (L : Layout n m) (H : Sheet n) : signal L H=H := by
  funext e
  simp [signal,detect]

theorem outside (L : Layout n m) (H : Sheet n) (e : Test n) (s h x y l : Bool) :
    (∃ t, sees L H e s t h x y l) ↔ Apex.Gate.address h x y := by
  simp only [original,Apex.actual,Apex.face,Apex.Gate.address]
  exact ⟨fun ⟨_,p,q,_⟩ => ⟨p,q⟩,
    fun ⟨p,q⟩ => ⟨false,p,q,fun _ _ _ _ v => Bool.false_ne_true v⟩⟩
theorem common (L : Layout n m) (e : Test n)
    (v : Apex.occupied true s t h x y l) :
    ∃ a : TotalAssignment, selection L e (pull a) ∧ labelled s t h x y l (pull (n:=n) (m:=m) a) ∧
      ∀ H, CNF.evalTotal a (formula L H)=true := by
  have f := (Apex.actual _ _ _ _ _ _ _).mp v
  refine ⟨push (lift L e s t h x y l),?_,?_,?_⟩
  · rw [section_eq]; exact (reads _ _ _ _ _ _ _ _).1
  · rw [section_eq]; exact (reads _ _ _ _ _ _ _ _).2
  intro H
  exact (material _ _ _).mpr (admissible ⟨f.1,f.2.1,fun a b _ => f.2.2 a b rfl⟩)

end
end KnotRoundTrip.Next.Shore.Panel
