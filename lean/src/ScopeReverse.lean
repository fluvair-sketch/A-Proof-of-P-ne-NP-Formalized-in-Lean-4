import ScopePacket

/-! The reverse map receives precisely one public word. The negative case is a constant contradiction. On a live word it prints exactly the constraints needed to exclude the absent three-position assignments. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open Overall (N)
open Elevator.Middle (asks)
def readWidth (z : W) :=
  ((Finset.range (N z)).filter (fun j => volume (j+1) ≤ N z)).card
theorem recover (w : N z=volume n) : readWidth z=n := by
  have d : (Finset.range (N z)).filter (fun j => volume (j+1) ≤ N z)=Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,w,strictly.le_iff_le]
    have := room n
    omega
  rw [readWidth,d,Finset.card_range]
def piece (z : W) (i : ℕ) : CNF :=
  if Overall.observed z (2*i+1) true then [] else [deny (ask (readWidth z) i)]
def table (z : W) : CNF := (List.range (slots (readWidth z))).flatMap (piece z)
def back (z : W) : CNF := if asks z then table z else impossible
theorem type_back (z : W) : (back z).Is3CNF := by
  unfold back;split
  · intro c h
    obtain ⟨i,_,v⟩ := List.mem_flatMap.mp h
    unfold piece at v;split at v
    · contradiction
    rw [List.mem_singleton.mp v];rfl
  exact impossible_type

theorem piece_iff (h : φ.Is3CNF) (l : live φ) (a : TotalAssignment)
    (t : Probe (width φ)) :
    CNF.evalTotal a (piece (middle φ) (index t))=true ↔ (marked a t → reaches φ t) := by
  have y := (verdict (width φ) h).mpr l
  have eq : Overall.observed (middle φ) (2*index t+1) true ↔ reaches φ t := by
    rw [←inquiry h t]
    exact (and_iff_right y).symm
  rw [piece,recover (measured h l)]
  split
  next k => exact iff_of_true rfl (fun _ => eq.mp k)
  next k =>
    rw [CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_true,denied]
    exact ⟨fun f b => (f b).elim,fun f b => k (eq.mpr (f b))⟩

theorem checks (a : TotalAssignment) (z : W) :
    CNF.evalTotal a (table z)=true ↔
    ∀ i<slots (readWidth z), CNF.evalTotal a (piece z i)=true := by
  simp [table,CNF.evalTotal,List.all_flatMap,List.all_eq_true]
theorem returns (h : φ.Is3CNF) : same (back (middle φ)) φ := by
  intro a
  have y : asks (middle φ) ↔ live φ := verdict _ h
  unfold back;split
  next l =>
    have p := y.mp l
    apply Bool.eq_iff_iff.mpr
    rw [checks,recover (measured h p),←resolution (spans φ).1 (spans φ).2 h a]
    constructor
    · intro g t;exact (piece_iff h p a t).mp (g _ (allowed t))
    intro g i b
    obtain ⟨t,rfl⟩ := all_questions b
    exact (piece_iff h p a t).mpr (g t)
  next l =>
    rw [no_entry]
    exact (Bool.eq_false_iff.mpr fun t => l (y.mpr ⟨a,t⟩)).symm

end
end KnotRoundTrip.Next.Scope
