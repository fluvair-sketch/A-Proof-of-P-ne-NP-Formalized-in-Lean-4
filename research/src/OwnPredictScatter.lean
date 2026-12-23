import OwnPredict

/-! The two scatter sweeps use the same predictor. A carry matters
only on slot zero of a real tape. No other carry entry is queried.
GATHER and SCATTER1 both replace the old flag at that slot. -/
namespace CoastlineQ.Own.Predict
open Complexity Complexity.TM Complexity.NTM.SingleTape
open scoped Classical
noncomputable section

variable {k : ℕ} (N : NTM k)
variable {i w o : Γ} {q : N.Q} {f : Fin k → Γw × Dir3} {g : Γw × Dir3}
  {d : Dir3} {a b : Γ} {p : SweepPos k} {rc lm lc : Fin k → Bool} {flag mat : Bool}

theorem scatter1_dir (x : Scatter1Data k N.Q) :
    direction N (SimQ.scatter1 x)=Dir3.right := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := x
  rfl

theorem scatter2_dir (x : Scatter2Data k N.Q) :
    direction N (SimQ.scatter2 x)=Dir3.left := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := x
  rfl

/-- At a head-bit cell the previous write flag is ignored. -/
theorem scatter1_row (hw : w≠Γ.blank) (head : p.2=0 → w=Γ.zero)
    (off : p.2≠0 → flag=false)
    (clear : p.2=0 → ∀ h : p.1.val<k, rc ⟨p.1.val,h⟩=false) :
    Row N (SimQ.scatter1 (q,f,g,d,a,b,p,rc,lm,flag,mat)) i w o
      (SimQ.scatter1 (q,f,g,d,a,b,advanceSweep k p,rc,lm,false,mat)) .right := by
  by_cases h : p.2=0
  · have e := head h
    subst w
    by_cases l : p.1.val<k
    · simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,scatter1Step,h,l,clear h l,color]
      exact ⟨rfl,rfl⟩
    simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,scatter1Step,h,l,color]
    rfl
  simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,scatter1Step,h,hw,off h,color]
  rfl

theorem scatter1_general (hi : i≠Γ.start) (hw : w=Γ.zero ∨ w=Γ.one) (ho : o≠Γ.start)
    (head : p.2=0 → w≠Γ.one) (off : p.2≠0 → flag=false)
    (clear : p.2=0 → ∀ h : p.1.val<k, rc ⟨p.1.val,h⟩=false) :
    Motion.regular (predictor N) (SimQ.scatter1 (q,f,g,d,a,b,p,rc,lm,flag,mat)) i w o :=
  regular_of N hi (binary hw).1 ho
    (scatter1_row N (binary hw).2 (fun h => hw.resolve_right (head h)) off clear)
    (scatter1_row N (by decide) (fun _ => rfl) off clear) (scatter1_dir N _)

theorem scatter1 (hi : i≠Γ.start) (hw : w=Γ.zero ∨ w=Γ.one) (ho : o≠Γ.start)
    (head : p.2=0 → w≠Γ.one) (off : flag=false)
    (clear : p.2=0 → ∀ h : p.1.val<k, rc ⟨p.1.val,h⟩=false) :
    Motion.regular (predictor N) (SimQ.scatter1 (q,f,g,d,a,b,p,rc,lm,flag,mat)) i w o :=
  scatter1_general N hi hw ho head (fun _ => off) clear

/-- Only a marker belonging to a left mover needs to be cleared.
The ordinary symbol slots ignore both marker and carry arrays. -/
theorem scatter2_row (hw : w≠Γ.start)
    (head : p.2=0 → ∀ h : p.1.val<k, ¬(w=Γ.one ∧ lm ⟨p.1.val,h⟩=true))
    (clear : p.2=0 → ∀ h : p.1.val<k, lc ⟨p.1.val,h⟩=false) :
    Row N (SimQ.scatter2 (q,g,d,a,b,p,lm,lc)) i w o
      (SimQ.scatter2 (q,g,d,a,b,retreatSweep k p,lm,lc)) .left := by
  by_cases h : p.2=0
  · by_cases l : p.1.val<k
    · simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,scatter2Step,h,l,hw,head h l,
        clear h l,color]
      rfl
    simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,scatter2Step,h,l,hw,color]
    rfl
  simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,scatter2Step,h,hw,color]
  rfl

theorem scatter2_general (hi : i≠Γ.start) (hw : w≠Γ.start) (ho : o≠Γ.start)
    (head : p.2=0 → ∀ h : p.1.val<k, ¬(w=Γ.one ∧ lm ⟨p.1.val,h⟩=true))
    (clear : p.2=0 → ∀ h : p.1.val<k, lc ⟨p.1.val,h⟩=false) :
    Motion.regular (predictor N) (SimQ.scatter2 (q,g,d,a,b,p,lm,lc)) i w o :=
  regular_of N hi hw ho (scatter2_row N hw head clear)
    (scatter2_row N (by decide) (fun _ _ e => (by decide : Γ.zero≠Γ.one) e.1) clear)
    (scatter2_dir N _)

theorem scatter2 (hi : i≠Γ.start) (hw : w≠Γ.start) (ho : o≠Γ.start)
    (head : p.2=0 → w≠Γ.one)
    (clear : p.2=0 → ∀ h : p.1.val<k, lc ⟨p.1.val,h⟩=false) :
    Motion.regular (predictor N) (SimQ.scatter2 (q,g,d,a,b,p,lm,lc)) i w o :=
  scatter2_general N hi hw ho (fun h _ e => head h e.1) clear

/-- At slot zero GATHER consumes a new head bit regardless of the
flag left by the preceding triple. -/
theorem gather_general {acc : Fin k → Γ} {z : Γ} {rf : Bool}
    (hi : i≠Γ.start) (hw : w=Γ.zero ∨ w=Γ.one) (ho : o≠Γ.start)
    (head : p.2=0 → w≠Γ.one) (off : p.2≠0 → rf=false) :
    Motion.regular (predictor N) (SimQ.gather (q,acc,a,b,p,rf,z)) i w o := by
  by_cases h : p.2=0
  · have e := hw.resolve_right (head h)
    subst w
    have row (u v : Γ) :
        Row N (SimQ.gather (q,acc,a,b,p,rf,z)) u .zero v
          (SimQ.gather (q,acc,a,b,advanceSweep k p,false,.blank)) .right := by
      simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep,h,color]
    exact regular_of N hi (by decide) ho (row _ _) (row _ _) (gather_dir N _)
  exact gather N hi hw ho head (off h)

end
end CoastlineQ.Own.Predict
#print axioms CoastlineQ.Own.Predict.scatter1
#print axioms CoastlineQ.Own.Predict.scatter2
#print axioms CoastlineQ.Own.Predict.gather_general
