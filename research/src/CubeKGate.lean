import CubeKWord
import CrossingQuery

/-! Use the existing KernelNormal.gate, including its chosen address.
No pulse rule, framing, new oracle or choice of crossing is added. -/
namespace KnotRoundTrip.Next.Saturation.Drop
open Complexity Weave.OddCube BarrierRoundTrip
open FinalWeave.Kernel Feedback.Native
open scoped Classical
noncomputable section
variable {p c y : W} {R : W → W} {q : Polynomial ℕ}

abbrev Contract (q : Polynomial ℕ) := Coast.Contract Shore.dom Shore.body Shore.width q
abbrev folded (q : Polynomial ℕ) (p c : W) := KernelNormal.mask q Shore.body (pair p c)
def normal (on : Bool) : Panel := fun i j =>
  decide (i=j ∨ (i = origin ∧ j=KernelNormal.extra ∧ on=true))
def physical (p c y : W) := normal (decide (¬demand p c y))

theorem universal (h : Contract q) (p c : W) :
    pair p c ∈ polyForallLang q Shore.body ↔ Crossing.Full p c := by
  rw [←show CoastlineQ.Pass Shore.bodyᶜ q p c ↔ Crossing.Full p c from Coast.packet h p c]
  simp only [mem_polyForallLang,CoastlineQ.Pass,Set.mem_compl_iff,not_not]

theorem cellwise (h : Contract q) (p c : W) :
    folded q p c=normal (decide (¬Crossing.Full p c)) := by
  funext i j
  rw [Bool.eq_iff_iff,folded,KernelNormal.cell,universal h,normal]
  simp only [decide_eq_true_iff]

theorem project_row (h : Contract q) (a : Crossing.contest R) (p c : W) :
    folded q p c=physical p c (defend R p c) := by
  have e : demand p c (defend R p c) ↔ Crossing.Full p c := Crossing.actual_row a
  rw [cellwise h,physical,propext e]

theorem bit_at (on : Bool) : normal on origin KernelNormal.extra = on := by
  cases on <;> rfl

theorem unchanged (on : Bool) (i j : Corner)
    (off : (i,j)≠(origin,KernelNormal.extra)) : normal on i j=normal false i j := by
  have d : ¬ (i = origin ∧ j=KernelNormal.extra) := fun t => off (Prod.ext t.1 t.2)
  simp only [normal,and_assoc.symm,d,false_and,or_false]

theorem exactly_one : normal true = overlay (normal false) (pulse (origin,KernelNormal.extra)) := by
  funext i j
  by_cases u : i = origin
  · by_cases v : j=KernelNormal.extra
    · subst i;subst j;rfl
    rw [unchanged _ _ _ (fun e => v (congrArg Prod.snd e))]
    simp [overlay,pulse,v,bitXor]
  rw [unchanged _ _ _ (fun e => u (congrArg Prod.fst e))]
  simp [overlay,pulse,beq_eq_false_iff_ne.mpr u,bitXor]

set_option maxHeartbeats 900000 in
theorem words : output (normal false)=1 ∧ output (normal true)=0xd93 := by
  constructor <;> rfl

theorem nonunit : output (normal true)≠1 := by rw [words.2];decide
theorem orientations (on : Bool) : charge (normal on) = on := by
  cases on
  · exact neutral words.1
  rw [exactly_one,linear,toggle,neutral words.1]
  rfl

theorem ordinary (h : Contract q) (p c : W) :
    output (folded q p c)=1 ↔ Crossing.Full p c := by
  rw [output,folded,←ThreeBarriers.same_fold,KernelNormal.check SecondExchange.odd_k15,universal h]

theorem on_bad (h : Contract q) (no : p∉Shore.Q) (l : c.length≤p.length^3) :
    folded q p c=normal true := by
  have fail : ¬Crossing.Full p c := fun u => no ((Shore.original _).mpr ⟨u.1,c,l,u.2⟩)
  rw [cellwise h,decide_eq_true fail]

theorem on_good (h : Contract q) (yes : Crossing.Full p c) :
    folded q p c=normal false := by rw [cellwise h,decide_eq_false (not_not.mpr yes)]

end
end KnotRoundTrip.Next.Saturation.Drop

