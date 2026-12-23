import OwnGate

/-! Different proposed inductive circuits may be defeated at a
single old query, provided their pruned gate counts fit jointly. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open NativeJoin (meet)
open scoped Classical
noncomputable section
variable {P : Packet} {A B : BoolInv 2 P.D.toTM.Q}

theorem intersection (a : closed P A) (b : closed P B) : closed P (meet A B) := by
  intro r ok
  have left := a r ok
  have right := b r ok
  have inside := ok.2
  unfold Stop.interior at inside
  unfold testTrialBits at left right ⊢
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [d] at inside left right
    cases z with
    | forbid => exact inside.elim
    | initial u =>
      simp only [testTrial] at left right ⊢
      split
      · rename_i h
        rw [ite_eq_left h] at left right
        exact (Bool.and_eq_true _ _).mpr ⟨left,right⟩
      · rfl
    | closure j m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act old
      obtain ⟨oldA,oldB⟩ := lift_prior old
      exact (Bool.and_eq_true _ _).mpr
        ⟨(Stop.transition _ _ _ _ _ _).mp left act oldA,
          (Stop.transition _ _ _ _ _ _).mp right act oldB⟩

def candidate (P : Packet) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ closed P (inv P C)

def tally (C : RawCircuit) := Nat.sqrt (2*C.encode.length)+1

theorem fuse_many {ι : Type} {D : RawCircuit} (base : candidate P D)
    (s : Finset ι) (C : ι → RawCircuit) (ok : ∀ i∈s, candidate P (C i)) :
    ∃ G : RawCircuit, candidate P G ∧ G.length≤D.length+∑ i∈s, tally (C i) ∧
      ∀ t m a v, inv P G t m a v=true ↔
        inv P D t m a v=true ∧ ∀ i∈s, inv P (C i) t m a v=true := by
  induction s using Finset.induction_on with
  | empty => exact ⟨D,base,by simp,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨G,u,l,v⟩ := ih (fun j hj => ok j (Finset.mem_insert_of_mem hj))
    obtain ⟨wf,g⟩ := ok i (Finset.mem_insert_self _ _)
    obtain ⟨F,w,p,h⟩ := reduce (P:=P) wf
    have fee : F.length≤Nat.sqrt (2*(C i).encode.length) := Nat.le_sqrt.mpr p
    obtain ⟨R,k,n,r⟩ := merge (P:=P) u.1 w
    refine ⟨R,⟨k,?_⟩,?_,?_⟩
    · rw [r,h];exact intersection u.2 g
    · rw [Finset.sum_insert fresh]
      unfold tally at *
      omega
    intro t m a v'
    rw [r,h,meet,Bool.and_eq_true,v,Finset.forall_mem_insert]
    tauto

end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.intersection
#print axioms CoastlineQ.Own.fuse_many
