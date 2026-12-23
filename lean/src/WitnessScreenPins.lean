import WitnessScreen

/-! The first control only tests the candidate profiles of the
equality family. On the four-port boards below every one of those
profiles violates one of two pin constraints. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip KnotRoundTrip.Next
open scoped Classical
noncomputable section

theorem address_bit (w : Bits) (a : ℕ) :
    Pinned.rest (Assignment.get (Wall.pre++w)) (a+2)=Assignment.get w a := by
  have len : Wall.pre.length=10 := rfl
  rw [Pinned.rest,Assignment.get,List.getElem?_append_right (by rw [len];omega),
    len,show a+2+8-10=a by omega]
  rfl

theorem restricted (b : Bool) (φ : CNF) (w : Bits)
    (h : ThreeSAT.Witness (pairFst (board b φ)) (Wall.pre++w)) :
    Assignment.get w 1=false ∧ Assignment.get w 2=false := by
  rw [board,Static.pack,pairFst_pair] at h
  obtain ⟨⟨ψ,e,_,hit⟩,_⟩ := h
  have same := CNF.encode_injective e
  subst ψ
  rw [←CNF.evalTotal_get_internal,Static.eval] at hit
  have truth := CNF.evalTotal_to3Aux_sound_internal _ (Pinned.counter (source b φ))
    (Pinned.gated (source b φ)) hit
  have side := ((Pinned.semantics _ _).mp truth).2.2.2
  have flag : Assignment.get (Wall.pre++w) 6=false := rfl
  have good := side.resolve_left (by rw [flag];decide)
  have pair := ((eval _ _ _).mp good).1
  exact ⟨(address_bit w 1).symm.trans pair.1,(address_bit w 2).symm.trans pair.2.1⟩

theorem profile {k i j l : ℕ} (a : i<k) (d : j<k) (e : l<2*k) :
    let w := List.ofFn (Inside.profile k i j l)
    Assignment.get w 1=true ∨ Assignment.get w 2=true := by
  intro w
  have f := Inside.chart (⟨i,a⟩ : Fin k) ⟨j,d⟩ ⟨l,e⟩
  have pos : 0<k := Nat.zero_lt_of_lt a
  have read (x : ℕ) (small : x≤2) : Assignment.get w x=Inside.plan k i j l x := by
    have inRange : x<w.length := by
      rw [show w.length=Inside.last k+1 from List.length_ofFn,Inside.last]
      omega
    rw [Assignment.get,List.getElem?_eq_getElem inRange]
    simp only [w,List.getElem_ofFn]
    rfl
  rw [read 1 (by decide),read 2 le_rfl]
  by_cases z : i=0
  · exact Or.inl ((f.row.exact 0 pos).mpr z.symm)
  · exact Or.inr ((f.row.prior 1 pos).mpr (show 1 ≤ i by omega))

theorem blind (b : Bool) (φ : CNF) : board b φ∈Wall.control := by
  rintro ⟨k,_,i,a,j,d,l,e,p⟩
  have pins := restricted b φ _ p
  have yes := profile a d e
  exact yes.elim (fun q => Bool.false_ne_true (pins.1.symm.trans q))
    (fun q => Bool.false_ne_true (pins.2.symm.trans q))

theorem mismatch (b : Bool) (φ : CNF) :
    Outside.mistake Wall.control (board b φ) ↔ b=true ∧ φ.Satisfiable := by
  simp only [Outside.mistake,language,blind,true_iff,not_not]

end
end Elevator.Screen
#print axioms Elevator.Screen.blind
#print axioms Elevator.Screen.mismatch
