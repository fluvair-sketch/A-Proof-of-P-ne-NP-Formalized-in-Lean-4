import OwnAuthorTableData

/-! Synchronize the physical position modulo the block width and
the simulator's exact tape/slot pair in both sweep directions. -/
namespace CoastlineQ.Own.Author
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
noncomputable section

variable {j p : ℕ} {s : SweepPos (j+1)}

private theorem pred_eq {n b : ℕ} (pos : 0<p) (same : p%b=(n+1)%b) :
    (p-1)%b=n%b := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel pos]
  exact same

theorem advance (h : aligned j s (p%block j)) :
    aligned j (advanceSweep (j+1) s) ((p+1)%block j) := by
  have eq : (p+1)%block j = (position s+1)%block j := Nat.ModEq.add_right 1 h.2
  rw [eq]
  obtain ⟨a,b⟩ := s
  have valid : a.val<j+1 := h.1
  fin_cases b
  · exact ⟨valid,rfl⟩
  · exact ⟨valid,rfl⟩
  change (if a.val+1<j+1 then a.val+1 else 0)<j+1 ∧
    (3*a.val+2+1+1)%block j=(3*(if a.val+1<j+1 then a.val+1 else 0)+0+1)%block j
  split
  · exact ⟨by omega,congrArg (· % block j) (by omega)⟩
  · refine ⟨Nat.succ_pos _,?_⟩
    rw [show 3*a.val+2+1+1=1+block j by unfold block;omega,Nat.add_mod_right]

theorem retreat (h : aligned j s (p%block j)) (pos : 0<p) :
    aligned j (retreatSweep (j+1) s) ((p-1)%block j) := by
  have eq : (p-1)%block j=(3*s.1.val+s.2.val)%block j := pred_eq pos h.2
  rw [eq]
  obtain ⟨a,b⟩ := s
  have valid : a.val<j+1 := h.1
  fin_cases b
  · change (if a.val=0 then j+1-1 else a.val-1)<j+1 ∧
      (3*a.val+0)%block j=(3*(if a.val=0 then j+1-1 else a.val-1)+2+1)%block j
    split
    · rename_i e
      refine ⟨by omega,?_⟩
      rw [e,show 3*(j+1-1)+2+1=block j by unfold block;omega,Nat.mod_self]
      exact Nat.zero_mod _
    · exact ⟨by omega,congrArg (· % block j) (by omega)⟩
  · exact ⟨valid,rfl⟩
  · exact ⟨valid,rfl⟩

theorem turn (h : aligned j (0,0) (p%block j)) (pos : 0<p) :
    aligned j (⟨j+1-1,by omega⟩,2) ((p-1)%block j) := by
  have eq := pred_eq (n:=0) pos h.2
  refine ⟨by change j+1-1<j+1;omega,?_⟩
  change (p-1)%block j = (3*(j+1-1)+2+1)%block j
  rw [eq,show 3*(j+1-1)+2+1=block j by unfold block;omega,Nat.mod_self,Nat.zero_mod]

theorem atHigh (h : aligned j s (verdictAddr j%block j)) : s=highSlot j := by
  obtain ⟨valid,eq⟩ := h
  have room : verdictAddr j<block j := by unfold verdictAddr block;omega
  rw [Nat.mod_eq_of_lt room] at eq
  have cap : position s ≤ block j := by
    unfold position block
    have bound := s.2.isLt
    omega
  rcases lt_or_eq_of_le cap with lt|full
  · rw [Nat.mod_eq_of_lt lt] at eq
    unfold position verdictAddr at eq
    have bound := s.2.isLt
    exact Prod.ext (Fin.ext (by change s.1.val=j;omega))
      (Fin.ext (by change s.2.val=1;omega))
  · rw [full,Nat.mod_self] at eq
    unfold verdictAddr at eq
    omega

end
end CoastlineQ.Own.Author
#print axioms CoastlineQ.Own.Author.advance
#print axioms CoastlineQ.Own.Author.retreat
#print axioms CoastlineQ.Own.Author.atHigh
