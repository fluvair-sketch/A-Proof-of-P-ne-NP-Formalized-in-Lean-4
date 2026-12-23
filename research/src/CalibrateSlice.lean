import CalibrateBudget

/-! The set of successful recalibrations is exactly a sound P subset.
Only the ONE fixed positive query is used. Nothing requires finding
the highest ticket or an optimal set of read positions. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

def revised (E : Gate) : Language :=
  {w | w∈ThreeSAT.Syntax.language ∧ E (panel w) (tag (panel w))=false}
def rest (g : W → W) (E : Gate) : Language :=
  {w | w∈ThreeSAT.Syntax.language ∧ loss g E (panel w)}
def issue (L : Language) : Gate :=
  fun z a => decide (¬(a=tag z ∧ Spot.data z∈L))

theorem revise_fp (p : Public E) : revised E∈P := by
  have v := p.comp (mem_FP_pair NameSwap.panel_fp (mem_FP_comp NameSwap.panel_fp tag_fp))
  have t : FPPred (fun w => w∈ThreeSAT.Syntax.language) :=
    exists_decisionFn_of_mem_P ThreeSAT.Syntax.language_mem_P
  apply FPPred.mem_P
  refine (t.and v.not).of_iff fun z => ?_
  simp [revised]

theorem sub (b : ∀ t, Built t (g t)) (s : safe g E) :
    revised E⊆ThreeSAT.language := by
  rintro w ⟨l,r⟩
  rw [ThreeSAT.language_eq_cnfsat_inter_syntax]
  exact ⟨Classical.byContradiction (fun n =>
    Bool.false_ne_true (r.symm.trans (after b s w n))),l⟩

theorem issue_fp {L : Language} (p : L∈P) : Public (issue L) := by
  have t : FPPred (fun z => z∈L) := exists_decisionFn_of_mem_P p
  have a := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP tag_fp)
  have k := mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp false)
  exact (a.and (t.comp k)).not.of_iff fun _ => decide_eq_true_iff.symm

theorem issue_safe (b : ∀ t, Built t (g t)) {L : Language} (p : L⊆ThreeSAT.language) :
    safe g (issue L) := by
  intro w
  change sound (cold (panel w)) (g (cold (panel w))) (issue L (panel w))
  intro a _ e
  obtain ⟨rfl,t⟩ := not_not.mp (of_decide_eq_false e)
  rw [Spot.data,NameSwap.entire] at t
  have u := p t
  rw [ThreeSAT.language_eq_cnfsat_inter_syntax] at u
  exact (lives b w).mpr u.1
theorem recover {L : Language} (p : L⊆ThreeSAT.language) : revised (issue L)=L := by
  ext w
  have j (v : w∈L) : w∈ThreeSAT.Syntax.language := by
    have u := p v
    rw [ThreeSAT.language_eq_cnfsat_inter_syntax] at u;exact u.2
  simp [revised,issue,Spot.data,NameSwap.entire,and_iff_right_of_imp j]

theorem realize (b : ∀ t, Built t (g t)) (L : Language) :
    (∃ E, Public E ∧ safe g E ∧ revised E=L) ↔ Boundary.soundSlice L :=
  ⟨by rintro ⟨E,p,s,rfl⟩;exact ⟨revise_fp p,(Boundary.safe_iff _).mpr (sub b s)⟩,
   fun ⟨p,s⟩ => ⟨issue L,issue_fp p,issue_safe b ((Boundary.safe_iff _).mp s),
     recover ((Boundary.safe_iff _).mp s)⟩⟩

theorem remaining (b : ∀ t, Built t (g t)) (p : Public E) (s : safe g E) :
    rest g E=Boundary.unresolved (revised E) := by
  have t := (realize b _).mp ⟨_,p,s,rfl⟩
  rw [Boundary.remainder t.2]
  ext w
  have u : loss g E (panel w) ↔ E (panel w) (tag (panel w))=true ∧ w∈SAT.language := forgotten b E w
  change (w∈ThreeSAT.Syntax.language ∧ loss g E (panel w)) ↔
    (w∈ThreeSAT.language ∧ ¬(w∈ThreeSAT.Syntax.language ∧ E (panel w) (tag (panel w))=false))
  rw [u,ThreeSAT.language_eq_cnfsat_inter_syntax,Set.mem_inter_iff]
  cases E (panel w) (tag (panel w)) <;> simp [and_comm]

theorem dichotomy (b : ∀ t, Built t (g t)) (p : Public E) (s : safe g E) :
    (rest g E=∅ ↔ revised E=ThreeSAT.language) ∧
    (rest g E=∅ ∨ NPComplete (rest g E)) ∧
    (rest g E∈P ↔ P=NP) := by
  rw [remaining b p s]
  exact Boundary.dichotomy ((realize b _).mp ⟨_,p,s,rfl⟩)

theorem qualitative (b : ∀ t, Built t (g t)) :
    (∀ E, Public E → safe g E → ∃ w∈ThreeSAT.Syntax.language, loss g E (panel w)) ↔
    PNP.ArithmeticTransfer.SourceTransfer := by
  rw [Positive.Lap.r1_strength]
  constructor
  · intro u eq
    have t := ThreeSAT.NPComplete_language.mem_P_iff_P_eq_NP.mpr eq
    obtain ⟨E,p,s,v⟩ := (realize b _).mpr ⟨t,(Boundary.safe_iff _).mpr Set.Subset.rfl⟩
    obtain ⟨w,l,f⟩ := u E p s
    exact Set.notMem_empty w (((dichotomy b p s).1.mpr v) ▸
      (show w∈rest g E from ⟨l,f⟩))
  intro sep E p s
  have t := ((dichotomy b p s).2.2).not.mpr sep
  have n : rest g E≠∅ := by
    rintro v
    apply t
    rw [v];exact FPPred.mem_P (FPPred.const False)
  obtain ⟨w,l,f⟩ := Set.nonempty_iff_ne_empty.mpr n
  exact ⟨w,l,f⟩
end
end KnotRoundTrip.Next.Calibration
