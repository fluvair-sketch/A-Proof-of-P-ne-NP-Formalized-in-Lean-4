import FWBorrowTerminal
import FWBorrowReturn

/-! For the actual finite history, determine precisely when a new short
    candidate can keep every previous row and repair a newly failed one.
    No identification of verification time with archive order is used. -/
namespace FinalWeave.LastStep
open Complexity KnotRoundTrip.Next Coast.Native
open Feedback.Native (agrees demand)
open CoastlineQ.Own.Cube (Fault forcedSet)
open CoastlineQ.Own.Cube.Bundle (Trail Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (answer failure log)
open scoped Classical
noncomputable section

variable {p c z : Bits} {F H : Bits → Bits} {n t : ℕ} {T : Finset Bits}

def repair (p : Bits) (old : List Bits) (z : Bits) :=
  ∃ c, agrees p c (z::old)

theorem on_core (a : Trail.Final F H p n T) {i : ℕ} (hi : i<n)
    (ht : t ≤ i) :
    repair p (log F H p t).tests (failure F H p i) ↔ t+1<n := by
  constructor
  · rintro ⟨c,fee,yes⟩
    obtain ⟨k,hk,no⟩ := Borrow.last_row a fee
    have late : t≤k := by
      by_contra! lt
      exact no (yes _ (List.mem_cons_of_mem _ ((a.mem (t:=t) (by omega)).mpr ⟨k,lt,rfl⟩)))
    have diff : k≠i := by
      rintro rfl
      exact no (yes _ (List.mem_cons_self ..))
    omega
  intro room
  let k := if i=t then t+1 else t
  have hk : k<n := by unfold k;split <;> omega
  have sep : i≠k := by unfold k;split <;> omega
  have ge : t≤k := by unfold k;split <;> omega
  have pass (j : ℕ) (lt : j<n) (ne : j≠k) :
      demand p (answer F H p k) (failure F H p j) :=
    Classical.byContradiction (fun bad => ne ((a.diagonal hk lt).mp bad))
  refine ⟨answer F H p k,(a.rows k hk).2.1.2.1,fun r m => ?_⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact pass i hi sep
  obtain ⟨j,before,rfl⟩ := (a.mem (t:=t) (by omega)).mp m
  exact pass j (by omega) (by omega)

/-- c can be an arbitrary merge, not necessarily the archived output.
    If it has preserved the prefix, its failure on T is necessarily new. -/
theorem advance_iff (a : Trail.Final F H p n T) (ht : t≤n)
    (keep : agrees p c (log F H p t).tests)
    (row : z∈T) (fail : ¬demand p c z) :
    z∉(log F H p t).tests ∧
    (repair p (log F H p t).tests z ↔ t+1<n) := by
  have fresh : z∉(log F H p t).tests := fun h => fail (keep.2 _ h)
  obtain ⟨i,hi,rfl⟩ := a.appears.mp row
  have after : t ≤ i := le_of_not_gt (fun lt => fresh ((a.mem ht).mpr ⟨i,lt,rfl⟩))
  exact ⟨fresh,on_core a hi after⟩

/-- The next literal archived answer already repairs the preceding row.
    This statement concerns only nonterminal turns. -/
theorem next_code (a : Trail.Final F H p n T) (room : t+1<n) :
    agrees p (answer F H p (t+1)) (failure F H p t :: (log F H p t).tests) := by
  refine ⟨(a.rows (t+1) room).2.1.2.1,fun r m => ?_⟩
  have inlog : r ∈ (log F H p (t+1)).tests := by
    rw [(a.rows t (by omega)).2.2.2.1]
    exact m
  obtain ⟨j,lt,rfl⟩ := (a.mem room.le).mp inlog
  exact Classical.byContradiction fun bad =>
    lt.ne ((a.diagonal room (lt.trans room)).mp bad)

theorem terminal (a : Trail.Final F H p (t+1) T) :
    let past := (log F H p t).tests
    let last := failure F H p t
    agrees p (answer F H p t) past ∧ ¬demand p (answer F H p t) last ∧
    (∀ c, agrees p c past → ¬demand p c last) ∧
    (∀ c : Bits, c.length≤p.length^3 → demand p c last →
      ∃ k<t, ¬demand p c (failure F H p k)) := by
  intro past last
  have before := Nat.lt_succ_self t
  have blocked : ¬repair p past last :=
    fun h => (Nat.lt_irrefl _) ((on_core a before le_rfl).mp h)
  refine ⟨⟨(a.rows t before).2.1.2.1,?_⟩,(a.diagonal before before).mpr rfl,?_,?_⟩
  · intro r m
    obtain ⟨i,h,rfl⟩ := (a.mem before.le).mp m
    exact Classical.byContradiction fun no => h.ne ((a.diagonal before (h.trans before)).mp no)
  · intro c keep hit
    apply blocked
    refine ⟨c,keep.1,fun z m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact hit
    exact keep.2 _ m
  intro c fee hit
  obtain ⟨k,lt,no⟩ := Borrow.last_row a fee
  have different : k≠t := by intro eq;subst k;exact no hit
  exact ⟨k,by omega,no⟩

end
end FinalWeave.LastStep
#print axioms FinalWeave.LastStep.on_core
#print axioms FinalWeave.LastStep.advance_iff
#print axioms FinalWeave.LastStep.next_code
#print axioms FinalWeave.LastStep.terminal
