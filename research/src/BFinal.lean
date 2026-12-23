import BCount
import JFive

/-! All quantified statements refer to the original plain gate.
This file proves the equivalence with separation and the sharp
lower bound in the finite-order observation model. It deliberately
does not assume a low-order bound for all polynomial-time machines. -/
namespace KnotRoundTrip.Next.Brunnian
open Complexity BarrierRoundTrip
open Weave.OddCube (Corner)
open Stars (W)
open Thread (Public Built ports)
open Plain (sound price discarded)
open scoped Classical
noncomputable section

def flat (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :=
  ∀ a∈ports x, ∀ w, groupWord (link d y a i s w)=1
def forced (g : W → W) (i : Corner) :=
  ∀ d, Public d → (∀ x, sound x (g x) (d x)) →
    ∃ x, ¬flat x (g x) (d x) i true

variable {g : W → W} {x y : W} {d : W → Bool}

theorem actual_left (b : Built x y) (s : sound x y d) (i : Corner) :
    ¬flat x y d i false ∧
    ∃ h, Shores.hole y h ∧ magnus 4 (link d y h i false (Pinned.easy++h))=1 ∧
      (∀ w, groupWord (link d y h i true w)=1) ∧ Plain.weight y h=1 := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  obtain ⟨_,v,e,t⟩ := pin b s i u
  refine ⟨?_,h,u,v,e,t⟩
  intro all
  have r := all h (Thread.allowed.mpr ((b.2.1 _).mp u.1)) (Pinned.easy++h)
  have q := zero 4 (by decide) _ r
  omega

theorem sharp {K I : Type} [Field K] [Fintype I]
    (b : Built x y) (s : sound x y d)
    (f : I → Cube.Reading K) (k : I → ℕ) (A : I → Finset K)
    (bound : ∀ j, Cube.Low (Shores.span x) (k j) (f j)) (mem : ∀ j w, w∈ports x → f j w∈A j)
    (compat : Cube.uses x d f) (i : Corner) :
    2^(Shores.span x-Cube.total k A)≤count x y d i true+1 ∧
    (Cube.total k A<Shores.span x → ¬flat x y d i true) := by
  have u := Cube.every b s f k A bound mem compat
  refine ⟨?_,fun small f' => ?_⟩
  · have v := u.1
    rw [pow_succ,Plain.amount b] at v
    rw [(entries b s i).2.1];omega
  have e := (all_empty i b s).mp f'
  have c := ((Plain.tight b _).mpr ((Register.characterization _ _ _).mp e)).2
  exact not_lt_of_ge (u.2.2 c) small

theorem criterion (fp : g∈FP) (b : ∀ x, Built x (g x)) (i : Corner) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ forced g i) ∧
    (P≠NP ↔ forced g i) ∧
    (P=NP ↔ ∃ d, Public d ∧ ∀ x,
      sound x (g x) (d x) ∧ flat x (g x) (d x) i true ∧ ¬flat x (g x) (d x) i false) := by
  have yes : P=NP ↔ ∃ d, Public d ∧ ∀ x, sound x (g x) (d x) ∧
      flat x (g x) (d x) i true ∧ ¬flat x (g x) (d x) i false := by
    rw [←Register.criterion fp b]
    constructor
    · rintro ⟨v,p,e⟩
      refine ⟨v,p,fun z => ?_⟩
      have t := ((Plain.tight (b z) _).mpr ((Register.characterization _ _ _).mp (e z))).1
      exact ⟨t,(all_empty _ (b z) t).mpr (e z),(actual_left (b z) t _).1⟩
    rintro ⟨v,p,h⟩
    exact ⟨v,p,fun x => (all_empty i (b x) (h x).1).mp (h x).2.1⟩
  have bound : P≠NP ↔ forced g i := by
    constructor
    · intro ne v p h
      by_contra! off
      exact ne (yes.mpr ⟨v,p,fun z => ⟨h z,off z,(actual_left (b z) (h z) _).1⟩⟩)
    intro on' eq
    obtain ⟨v,p,all⟩ := yes.mp eq
    obtain ⟨z,w⟩ := on' v p (fun x => (all x).1)
    exact w (all z).2.1
  exact ⟨Positive.Lap.r1_strength.trans bound,bound,yes⟩

/-- The coefficient is recovered from the 32-state calculation.
The passage to the usual normalized Jones polynomial, and its
specialization for other leaf counts, are proved in the paper. -/
def unit8 : ℤ := Jones.Five.tr (Jones.Five.start*Jones.Five.start)/(2*2*2^8)
def tally (x y : W) (d : W → Bool) (i : Corner) (s : Bool) : ℤ :=
  unit8 * (count x y d i s:ℤ)
theorem calibrated : unit8= -48 := by rw [unit8,Jones.Five.actual];decide

theorem receipts (b : Built x y) (s : sound x y d) (i : Corner) :
    tally x y d i false - tally x y d i true= -48 ∧
    tally x y d i false + tally x y d i true= -48*(price x y d:ℤ) ∧
    (tally x y d i true=0 ↔ flat x y d i true) := by
  obtain ⟨l,r,_⟩ := entries b s i
  have z : flat x y d i true ↔ price x y d=1 :=
    (all_empty i b s).trans ((Register.characterization _ _ _).trans
      ((Plain.tight b _).symm.trans (and_iff_right s)))
  rw [tally,tally,calibrated,l,r,z,Plain.amount b]
  omega

theorem opposing {n : ℕ} (j : Fin n) (b : Built (Peak.source j) y) (i : Corner) :
    let z := Peak.source j
    let u := Peak.refusal z
    let v := Top.addRoot z
    (tally z y v i false-tally z y u i false= -48) ∧
    ((-tally z y v i true)-(-tally z y u i true)=48) ∧
    flat z y u i true ∧ ¬flat z y v i true := by
  obtain ⟨ok,t,a,c,_⟩ := Top.one_three j b
  obtain ⟨u1,u2,u3⟩ := receipts b ok i
  obtain ⟨v1,v2,v3⟩ := receipts b t i
  rw [a] at u2
  rw [c] at v2
  dsimp only
  rw [←u3,←v3]
  omega

end
end KnotRoundTrip.Next.Brunnian
