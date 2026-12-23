import FourthPeak
import ApexCount

/-! Read the six original labels on the formula printed from the P word alone. The control pins are actual data bits. Neither the input formula nor its answer occurs in the definition of the observation. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Shore.Apex.Gate (Profile mask count)
variable {s t h p q l d : Bool}
def pins (a : TotalAssignment) (s t h p q l : Bool) :=
  a 0=s ∧ a 1=t ∧ a 2=h ∧ a 4=p ∧ a 5=q ∧ a 3=l
def rawSlot (φ : CNF) (s t h p q l : Bool) :=
  ∃ a, CNF.evalTotal a φ=true ∧ pins a s t h p q l
def sees (z : W) := rawSlot (Scope.back z)
def mark (x : W) := decide (x∉SAT.language)
def labels (s t h p q l : Bool) : TotalAssignment
  | 0 => s
  | 1 => t
  | 2 => h
  | 3 => l
  | 4 => p
  | _ => q
theorem original (x : W) :
    sees (middle x) s t h p q l ↔ Apex.occupied (mark x) s t h p q l := by
  rw [Apex.actual]
  have f : Scope.same (Scope.back (middle x)) (board (Tandem.middle x)) := reads x false
  constructor
  · rintro ⟨a,g,v⟩
    have y := (actual _ _).mp ((f a).symm.trans g)
    obtain ⟨i,j,k,u,r,b⟩ := v
    refine ⟨fun e => u.symm.trans (y.1.1 (k.trans e)),
      fun e => r.symm.trans (y.1.2 (k.trans e)),fun u v w m n => ?_⟩
    exact (show x∉SAT.language from of_decide_eq_true w)
      ((truth x).mp (hard y ⟨i.trans m,j.trans n,k.trans u,b.trans v⟩))
  rintro ⟨k,g,b⟩
  have e : high (labels s t h p q l) → Tandem.test (Tandem.middle x) := by
    rintro ⟨i,j,r,u⟩
    apply (truth x).mpr
    exact Classical.byContradiction fun d => b r u (decide_eq_true d) i j
  obtain ⟨a,v,u⟩ := realize (a:=labels s t h p q l) ⟨k,g⟩ e
  exact ⟨a,(f a).trans ((actual _ _).mpr v),
    u 0 (by decide),u 1 (by decide),u 2 (by decide),
    u 4 (by decide),u 5 (by decide),u 3 (by decide)⟩
theorem same_labels (x : W) (d : Bool) :
    rawSlot (Scope.reverse d (middle x)) s t h p q l ↔ sees (middle x) s t h p q l := by
  unfold sees rawSlot
  exact exists_congr fun a => and_congr (by rw [Scope.reverses d _ a]) Iff.rfl
def bit (z : W) (s : Bool) : Profile := fun t h p q l => decide (sees z s t h p q l)
theorem image (x : W) (s : Bool) : bit (middle x) s=mask (mark x) s := by
  funext t h p q l
  apply Bool.eq_iff_iff.mpr
  rw [bit,decide_eq_true_eq,original,Apex.Gate.simple]
def slots (z : W) (s : Bool) := count (bit z s)
theorem counts (x : W) :
    slots (middle x) false=20 ∧
    slots (middle x) true=(if x∈SAT.language then 20 else 19) := by
  simp only [slots,image,Apex.Gate.count_mask,mark]
  by_cases k : x∈SAT.language <;> simp [k]
def lamp (z : W) (s t h p q l : Bool) :=
  Timing.read (Timing.block true (bit z s t h p q l))
def parity (z : W) (h p q l : Bool) :=
  (lamp z false false h p q l ^^ lamp z false true h p q l) ^^
  (lamp z true false h p q l ^^ lamp z true true h p q l)
theorem unique (x : W) (h p q l : Bool) :
    parity (middle x) h p q l=(mark x && h && !p && !q && l) := by
  simp only [parity,lamp,Timing.fold,image,mask]
  cases mark x <;> cases h <;> cases p <;> cases q <;> cases l <;> rfl
theorem exterior (x : W) :
    (∃ t, sees (middle x) s t h p q l) ↔ (h=true → p=false) ∧ (h=true → q=false) := by
  simp only [original,Apex.actual,Apex.face]
  exact ⟨fun ⟨_,k,u,_⟩ => ⟨k,u⟩,
    fun ⟨k,u⟩ => ⟨false,k,u,fun _ _ _ _ v => Bool.false_ne_true v⟩⟩

end
end KnotRoundTrip.Next.Fourth
