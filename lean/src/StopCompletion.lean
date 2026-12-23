import StopTick

/-! Correct negative answers on the same clock interval. Show exactly
which exit is needed and produce the two readings on the same actual
answer machine under the collapse hypothesis. -/
namespace BarrierRoundTrip.Together
open Complexity
open Stars (W vertex)
open Preset (oddBit)
open Thread (Built Public)
open Weave.OddCube (Corner)
open TwistSeal (Rail)
open FiberBalance (Rails)
open scoped Classical
noncomputable section

def countedAnswers (x y : W) (i : Corner) (d : W → Bool) (t : ℕ) : Rail :=
  fun s => oddBit ((Plain.completed x y i d s).card * t)

def answerFits (x y : W) (i : Corner) (d : W → Bool) (n A B : ℕ) :=
  ∃ (v : Rails) (r : ℤ → Bool),
    (∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → ∀ s,
       ((v (j-1) s ^^ v j s) ^^ r j) = Plain.adjusted x y i d j s) ∧
    v (-(n:ℤ)-1)=countedAnswers x y i d A ∧ v n=countedAnswers x y i d B

theorem answer_load {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (i : Corner) (d : W → Bool) (t : ℕ) :
    countedAnswers x y i d t=if d h then zero else load x y i t := by
  have even : (Thread.ports x).card%2=0 := by
    rw [Plain.size_of_ports,Shores.span,show 2*x.length+6=2*x.length+5+1 by omega,
      Nat.pow_succ,Nat.mul_mod_left]
  cases e : d h
  · funext s;simp [countedAnswers,Plain.capacity ok u,e,load]
  · funext s
    simp [countedAnswers,Plain.capacity ok u,e,zero,oddBit]
    rw [Nat.mul_mod,even];simp

theorem answers_iff {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (i : Corner) (d : W → Bool) (n A B : ℕ) :
    answerFits x y i d n A B ↔ d h=true ∨ oddBit A ≠ oddBit B := by
  rw [answerFits,answer_load ok u,answer_load ok u,Plain.adjusted_iff ok u]
  cases e : d h
  · simp only [Bool.false_eq_true,ite_false,false_or]
    have orig := boundary_iff ok i n A B
    unfold fits Plain.conservative at orig
    rw [Plain.computed ok i] at orig
    exact orig
  · simp only [ite_true,true_or,iff_true]
    exact ⟨fun _ => zero,fun _ => false,fun _ _ _ _ => rfl,rfl,rfl⟩

theorem same_interval {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (i : Corner) (d : W → Bool) (n : ℕ) (I : Interval) :
    answerFits x y i d n I.alarm I.stopwatch ↔ d h=true := by
  rw [answers_iff ok u,I.totals];simp

theorem truthful_clock {x y : W} (ok : Built x y) (d : W → Bool)
    (n : ℕ) (i : Corner) (I : Interval) :
    Plain.truthful x y d ∧ answerFits x y i d n I.alarm I.stopwatch ↔
    Plain.matching x y d := by
  obtain ⟨h,u,_⟩ := Thread.unique ok
  rw [same_interval ok u,← Plain.works_iff ok,Plain.works]
  exact and_congr_right fun _ => ⟨fun on j m => (Plain.closure_iff ok u _ _ _).mpr on,
    fun all => (Plain.closure_iff ok u i _ n).mp (all i n)⟩

/-- Full input and actual time. The machine may finish before the
prescribed stop, but the stopwatch runs to the stop regardless. -/
def deadline (d : ℕ) (y : W) (s : ℕ) : Interval :=
  ⟨s,s+Preset.Machine.budget d y,by omega⟩

theorem concrete {g : W → W} (fg : g ∈ FP) (ok : ∀ x, Built x (g x))
    (eq : P=NP) :
    ∃ (n : ℕ) (M : TM n) (f : W → W) (d : ℕ), f ∈ FP ∧
      Public (Plain.declines g f) ∧
      ∀ x s, let y := g x
             let I := deadline d y s
             I.alarm=I.stopwatch ∧
             (∀ a, vertex y a →
                let z := pair y a
                Plain.answer y a (f z) ∧ Plain.back (Plain.down f z)=z ∧
                Preset.Machine.atBell M z (f z) I.alarm=true ∧
                Preset.Machine.atBell M z (f z) I.stopwatch=true) ∧
             Plain.truthful x y (Plain.declines g f x) ∧
             ∀ i m, answerFits x y i (Plain.declines g f x) m I.alarm I.stopwatch ∧
               ¬fits x y i m I.alarm I.stopwatch := by
  obtain ⟨n,M,f,d,ff,all⟩ := Preset.Machine.coexist ok ((Plain.ordinary_iff fg ok).mpr eq)
  refine ⟨n,M,f,d,ff,Plain.reads fg ff,fun x s => ?_⟩
  let y := g x
  let I := deadline d y s
  have same : I.alarm=(Preset.Machine.preset d y).readAt := by
    change s+Preset.Machine.budget d y-s=Preset.Machine.budget d y
    omega
  have matchAt : Plain.matching x y (Plain.declines g f x) := by
    intro a q
    have v := ((ok x).2.1 a).mpr (Thread.allowed.mp q)
    have hit := (all x a v).1
    apply Bool.eq_iff_iff.mpr
    rw [Plain.declines,Thread.marked,decide_eq_true_iff,Shores.hole,and_iff_right v,
      ← (Plain.once hit).2.2]
    cases Cut.tag (f (pair (g x) a)) <;> decide
  have truth := ((Plain.works_iff (ok x) _).mpr matchAt).1
  refine ⟨I.totals,?_,truth,fun i m => ⟨((truthful_clock (ok x) _ m i I).mpr matchAt).2,
    (collision (ok x) i m I).2.2⟩⟩
  intro a v
  have program := all x a v
  have byAlarm : Preset.Machine.atBell M (pair y a) (f (pair y a)) I.alarm=true :=
    same.symm ▸ program.2.2.1
  exact ⟨program.1,program.2.1,byAlarm,I.totals ▸ byAlarm⟩

end
end BarrierRoundTrip.Together
#print axioms BarrierRoundTrip.Together.answers_iff
#print axioms BarrierRoundTrip.Together.same_interval
#print axioms BarrierRoundTrip.Together.truthful_clock
#print axioms BarrierRoundTrip.Together.concrete
