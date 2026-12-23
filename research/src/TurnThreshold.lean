import TurnGrowth

/-! Exact boundary for an answer-dependent winding: an explicit
polynomial-length representative exists precisely if only finitely
many inputs are missed. This is stronger for each fixed answerer
than being able to decide which inputs are missed. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

open Positive.Lap (missed RunsOn)
variable {f : W → W}

theorem finite_iff (f : W → W) :
    (∃ g∈FP, realizes f g) ↔ (missed f).Finite := by
  constructor
  · rintro ⟨g,t,p⟩
    obtain ⟨k,l⟩ := short t
    refine (Sparse.window k).finite_toSet.subset fun x s => mem_keySet.mpr ⟨?_,True.intro⟩
    by_contra! m
    have a := (dichotomy f x).2.mpr s
    have b : 2^x.length≤balance f x :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans a
    have e := cost (g x)
    rw [show B2.exp (g x)=2*(balance f x:ℤ) from p x,abs_of_nonneg (by positivity)] at e
    have := l x m.le
    omega
  intro h
  let k := fun y => shortest (span y) (unpaid f y)
  refine ⟨_,ite_mem_finset_mem_FP k h.toFinset,fun x => ?_⟩
  by_cases t : x∈missed f
  · rw [ite_eq_left (h.mem_toFinset.mpr t)]
    exact (optimal _ _).2.1.trans (populations _ _).2
  rw [ite_eq_right (mt h.mem_toFinset.mp t),(dichotomy f x).1.mpr t]
  rfl

theorem finite_forces (u : f∈FP) (t : (missed f).Finite) : P=NP := by
  have p := Sparse.finite _ t
  have e : Sparse.language (Sparse.oracle (missed f))=missed f := by
    ext a;simp [Sparse.language,Sparse.oracle]
  rw [e] at p
  exact (Positive.Lap.classification u).2.mp p

theorem full (r : RunsOn (fun _ => True) f) :
    (∀ x, balance f x=0) ∧ realizes f (fun _ => []) := by
  have a (x) : balance f x=0 := by
    apply (dichotomy f x).1.mpr
    intro e
    obtain ⟨h,t⟩ := (Positive.Lap.missed_iff _ _).mp e
    exact t (r.2.1.2 _ trivial _ ((Positive.Lap.probe_yes x).mpr h)).1
  exact ⟨a,fun x => by rw [a];rfl⟩

theorem threshold : (∃ f∈FP, ∃ g∈FP, realizes f g) ↔ P=NP := by
  refine ⟨fun ⟨_,t,p⟩ => finite_forces t ((finite_iff _).mp p),fun e => ?_⟩
  obtain ⟨f,h⟩ := Positive.Lap.uniform.mpr e
  exact ⟨f,h.1,_,constFn_mem_FP _,(full h).2⟩

def target := ∀ f∈FP, ∀ k, ∃ x : W, k<x.length ∧ 2^(x.length+3)≤balance f x

theorem closed : target ↔ PNP.ArithmeticTransfer.SourceTransfer := by
  rw [Positive.Lap.r1_strength]
  constructor
  · intro t e
    obtain ⟨f,h⟩ := Positive.Lap.uniform.mpr e
    obtain ⟨x,_,a⟩ := t f h.1 0
    rw [(full h).1 x] at a
    exact (show 0<2^(x.length+3) by positivity).not_ge a
  intro sep f t k
  have v : (missed f).Infinite := fun h => sep (finite_forces t h)
  obtain ⟨x,h,l⟩ := (Sparse.infinite_iff _).mp v k
  exact ⟨x,l,(dichotomy _ _).2.mpr h⟩

end
end KnotRoundTrip.Next.Turns
