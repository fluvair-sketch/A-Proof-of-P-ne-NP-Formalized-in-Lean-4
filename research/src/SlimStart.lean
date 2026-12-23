import SlimPad

/-! The seam of an arbitrary one-work plus readable-output machine.
When the probe sees ordinary input, it remains in the prescribed
state. The real virtual checkpoint begins at a blank. All three
initial tapes are functions of the public short word alone. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}
variable {M : TM 1} {z y : Bits}

def openAt (M : TM 1) (p : Bits) : Cfg 1 M.Q :=
  ⟨M.qstart,line (pairFst p),fun _ => line (pairSnd p),line p⟩

def wait : TM 1 where
  Q := Bool
  qstart := false
  qhalt := true
  δ := fun _ i w o => (decide (i=Γ.blank),fun j => readBackWrite (w j),readBackWrite o,
    idleDir i,fun j => idleDir (w j),idleDir o)
  δ_right_of_start := fun _ i w o =>
    ⟨idleDir_right_of_start,fun _ => idleDir_right_of_start,idleDir_right_of_start⟩
def enter (M : TM 1) := seqTM wait M
theorem parked (M : TM 1) : Park (enter M) := by
  refine ⟨Sum.inl_ne_inr,fun g h b o => ?_⟩
  change Sum.inl (β:=M.Q) (decide (g=Γ.blank))=Sum.inl false ∧
    (g≠Γ.start → idleDir g=Dir3.stay)
  exact ⟨congrArg Sum.inl (decide_eq_false h),fun u => by cases g <;> simp_all [idleDir]⟩

theorem compile_park (M : TM 1) (k : Park M) : Starts M.descOfTM := by
  refine ⟨M.descOfTM_wf,UTMBody.descOfTM_entries_ne_nil M,?_,?_⟩
  · rw [←Verdict.initial,←Verdict.halt]
    exact fun h => k.1 (Verdict.injective _ h)
  intro i h a o
  have e : a=(fun _ => a 0) := funext fun j => congrArg a (Subsingleton.elim j 0)
  rw [e,←Verdict.initial]
  have s := k.2 i h (fun _ => a 0) o
  refine ⟨(Verdict.transition M M.qstart i (a 0) o).1.trans (congrArg (Verdict.index M) s.1),?_⟩
  intro g
  change (if i=Γ.start then Dir3.right else
    (M.descOfTM.lookup (M.stateEquiv M.qstart).val i (a 0) o).di)=Dir3.stay
  rw [ite_eq_right g,M.descOfTM_lookup,descAct,Equiv.symm_apply_apply]
  exact s.2 g

theorem blank (p : Bits) : (line p).read=Γ.blank :=
  Tape.init_ofBool_cells_ge _ _ le_rfl
theorem stay (p : Bits) : transitionTape (line p)=line p :=
  transitionTape_eq_self (by rw [blank];decide)
theorem hold (p : Bits) : transitionInput (line p)=line p :=
  transitionInput_eq_self (by rw [blank];decide)
def seam (z : Bits) : Cfg 1 wait.Q := {openAt wait z with state := true}

theorem start (z : Bits) : wait.reachesIn 1 (openAt wait z) (seam z) := by
  refine .step (c':=seam z) ?_ .zero
  rw [TM.step,ite_eq_right (show (openAt wait z).state≠wait.qhalt by
    change false≠true;decide)]
  change some (Cfg.mk (decide ((line (pairFst z)).read=Γ.blank))
    (transitionInput (line (pairFst z))) (fun _ => transitionTape (line (pairSnd z)))
    (transitionTape (line z)) : Cfg 1 Bool)=_
  simp only [stay,hold,blank,decide_true];rfl

theorem hand {c : Cfg 1 M.Q} (r : M.reachesIn H (openAt M z) c) :
    (enter M).reachesIn (1+1+H) (openAt (enter M) z) (phase2Wrap wait M c) := by
  refine seqTM_reachesIn_of_reachesIn wait M (start z) rfl ?_
  change M.reachesIn H ⟨M.qstart,transitionInput (line (pairFst z)),
    fun _ => transitionTape (line (pairSnd z)),transitionTape (line z)⟩ c
  simp only [hold,stay]
  exact r

end
end KnotRoundTrip.Next.Shore.Slim
