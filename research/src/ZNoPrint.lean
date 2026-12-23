import ZBoundary

/-! Uniform sign and exact signed word are different demands.
Even a correct diagnosis of membership by sign would not supply
the full power for the constant refusal rule. -/
namespace KnotRoundTrip.Next.Readout
open Complexity Complexity.SAT BarrierRoundTrip
open VerifierLift.Anchor (count count_fp reserve)
open Thread (Built)
open Stars (W)
open Register (deny)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

def expand (x : W) := (Control.exampleCNF (count x)).encode

theorem generate : expand∈FP := by
  let piece := Control.clause.encode ++ [true,false]
  have e (l : List ℕ) :
      (l.flatMap (fun _ => piece))=(Control.exampleCNF l.length).encode := by
    induction l with
    | nil => rfl
    | cons i t ih =>
      rw [List.flatMap_cons,ih,List.length_cons,Control.exampleCNF,Control.exampleCNF,List.replicate_succ,CNF.encode_cons]
  apply mem_FP_of_eq (flatMap_range_mem_FP (constFn_mem_FP piece) count_fp.mem_FP)
  intro x
  simp only [e,List.length_range,List.length_replicate,expand]

theorem long (x : W) : count x ≤ (expand x).length-Nat.sqrt (expand x).length := by
  have len : (expand x).length=14*count x := (Control.examples _).2
  rw [len]
  cases h : count x with
  | zero => simp
  | succ a =>
    have z := Nat.sqrt_le' (14*(a+1))
    by_contra! bad
    have y : 13*(a+1)≤Nat.sqrt (14*(a+1)) := by omega
    have q := (Nat.pow_le_pow_left y 2).trans z
    nlinarith

theorem bright (x : W) : expand x∈ThreeSAT.language :=
  (ThreeSAT.mem_language_iff_witness _).mpr
    ⟨_,(Control.bright_iff _).mp (Control.examples (count x)).1⟩

theorem noPrint {g : W → W} (b : ∀ x, Built x (g x)) (_i : Corner)
    (w : W → Tape) (print : Printer w) :
    ∃ n, ∀ x : W, n≤x.length →
      Brunnian.magnus 4 (w (expand x))≠TwistWord.index (expand x) deny := by
  let m := fun x => 2+ways 4 0 true (w (expand x))+ways 4 0 false (w (expand x))
  have upper : UnaryFn m := ((UnaryFn.const 2).add ((tally 4 w print 0 true).comp generate)).add
    ((tally 4 w print 0 false).comp generate)
  obtain ⟨n,q⟩ := reserve upper
  refine ⟨n,fun x l e => ?_⟩
  have lo := (Nat.pow_le_pow_right (by decide : 0<2) (long x)).trans
    (TwistWord.high (b _) (bright x))
  have z := q x l
  unfold m at z
  rw [top] at e
  omega

theorem actually_impossible {g : W → W} (b : ∀ x, Built x (g x)) (i : Corner) :
    ¬Same g deny i := by
  rintro ⟨w,h,ok⟩
  obtain ⟨n,z⟩ := noPrint b i w h
  let u := List.replicate n false
  exact z u (by simp [u]) ((extracted (ok (expand u))).trans (TwistWord.entry (b _) _ i))

theorem contrast {g : W → W} (b : ∀ x, Built x (g x)) (i : Corner) :
    Thread.Public deny ∧ (∀ x, Plain.sound x (g x) (deny x)) ∧
    ¬Same g deny i ∧ (SameSign g deny i ↔ P=NP) := by
  have x : ∀ x, Plain.sound x (g x) (deny x) := fun _ => Register.safe_deny _ _
  exact ⟨Register.quick,x,actually_impossible b i,decidePositive b x i,fun eq => tiny b eq i x⟩
end
end KnotRoundTrip.Next.Readout
