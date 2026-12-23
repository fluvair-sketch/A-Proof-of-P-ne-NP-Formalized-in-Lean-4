import OriginBands

/-! Compile a deletion of any finite list of printed questions. The circuit accepts exactly the original positives off the deletion set; the global bound concerns every word of the correct bit length, not a promise table. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open KnotRoundTrip.Next.Coast
open Early.Words (exactWord exact_cost exact_shape field)
variable {D : Finset Bits} {w : ℕ} {C : RawCircuit}
theorem formula (f : ∀ i∈D, i.length=w) :
    ∃ F : BoolFormula, Groups.legal w F ∧ F.size ≤ 1+(6*w+5)*D.card ∧
      ∀ z : Bits, z.length=w → (F.eval (Table.atBit z)=true ↔ z∉D) := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨.tru,by simp [Groups.legal,BoolFormula.vars],by simp [BoolFormula.size],
      by simp [BoolFormula.eval]⟩
  | @insert y D h ih =>
    obtain ⟨F,s,c,e⟩ := ih (fun i p => f _ (Finset.mem_insert_of_mem p))
    have l := f _ (Finset.mem_insert_self y D)
    have g := exact_cost 0 y
    rw [l] at g
    refine ⟨.conj F (.neg (exactWord 0 y)),?_,?_,?_⟩
    · intro i p
      simp only [BoolFormula.vars,Finset.mem_union] at p
      exact p.elim (s i) fun u => by simpa [l] using exact_shape u
    · simp only [BoolFormula.size,Finset.card_insert_of_notMem h,Nat.mul_add,Nat.mul_one];omega
    intro z p
    have eq : (exactWord 0 y).eval (Table.atBit z)=true ↔ z=y :=
      field [] z [] (by simp) rfl (p.trans l.symm)
    simp only [BoolFormula.eval,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
      eq,e _ p,Finset.mem_insert]
    tauto

def remove (A : Set Bits) (D : Finset Bits) := {z | z∈A ∧ z∉D}
def widthCost (w g n : ℕ) := g+2+(6*w+5)*n
theorem build (v : 0<w) (t : C.WellFormed w) (f : ∀ i∈D, i.length=w) :
    ∃ G : RawCircuit, G.WellFormed w ∧ G.length≤widthCost w C.length D.card ∧
      ∀ z : Bits, z.length=w → (z∈allowed G ↔ z∈remove (allowed C) D) := by
  obtain ⟨F,g,l,k⟩ := formula f
  obtain ⟨u,r,e⟩ := Raw.render w F v g
  obtain ⟨R,q,d,j⟩ := Raw.conjunction t u
  refine ⟨R,q,by unfold widthCost;omega,fun z p => ?_⟩
  change Binary.observe R z=true ↔ Binary.observe C z=true ∧ z∉D
  rw [j _ p,e _ p,Bool.and_eq_true,k _ p]

def baseCost (C : RawCircuit) := min C.length (Nat.sqrt (2*C.encode.length))
theorem base (p : C.WellFormed w) :
    ∃ D : RawCircuit, D.WellFormed w ∧ D.length ≤ baseCost C ∧
      ∀ z : Bits, z.length=w → (z∈allowed D ↔ z∈allowed C) := by
  obtain ⟨D,h,s,e,u,v⟩ := Prune.shrink_full p
  refine ⟨D,h,le_min s (Nat.le_sqrt.mpr (by omega)),?_⟩
  intro z k
  simp only [allowed,Set.mem_ofPred_eq,Binary.observe,v z k]

def deletionCost (P : Packet) (C : RawCircuit) (n : ℕ) :=
  Table.price (width P.w) (widthCost (width P.w) (baseCost C) n)
theorem compile (baseOK : C.WellFormed (width P.w))
    (len : ∀ i∈D, i.length=width P.w)
    (law : stable P (remove (allowed C) D)) :
    ∃ G : RawCircuit, candidate P G ∧ G.encode.length≤deletionCost P C D.card ∧
      ∀ z : Bits, z.length=width P.w → (z∈allowed G ↔ z∈remove (allowed C) D) := by
  obtain ⟨B,v,m,k⟩ := base baseOK
  obtain ⟨G,s,w,e⟩ := build (by unfold width;omega) v len
  have eq (x : Bits) (t : x.length=width P.w) :
      x∈allowed G ↔ x∈remove (allowed C) D := by
    rw [e x t];exact and_congr (k x t) Iff.rfl
  have g : Code P G (remove (allowed C) D) (remove (allowed C) D) :=
    ⟨s,fun _ t => ⟨(eq _ t).mpr,(eq _ t).mp⟩⟩
  refine ⟨_,admissible g law,?_,eq⟩
  apply (RawCircuit.encode_length_le _ _ G rfl s.2).trans
  exact Table.mono (w.trans (by unfold widthCost;omega))

end
end CoastlineQ.Own.Origin
