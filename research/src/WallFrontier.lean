import WallRuns
import CutFrontier
import RingActive

/-!
The desired link: an information cut along a real accepting history
excludes a trace whose splice gives a real K15 obstruction, on every
legal outer address of the mixed input. All checks use the publicly
printed word of the circuit. The counterfactual may differ from cut
to cut; it is not a guessed answer from the current computation.
-/
namespace Elevator.Wall
open Complexity Finset BarrierRoundTrip KnotRoundTrip.Next PNP.ClockBridge
open PNP.TriangleSimulation (orbit)
open Horizontal.Frontier
open scoped Classical
noncomputable section

variable {k l : ℕ} {P : OneHead} {t : Inside.Data k → ℕ} {G : W → W}
    {σ : Circuit.Port → Circuit.Port}

def barrier (P : OneHead) (t : Inside.Data k → ℕ) (u : Inside.Data k)
    (i : Fin (Inside.cuts k)) (r j : ℕ) :=
  j<t u ∧ layer P (wall k i) (history P t i) (P.start (input u u)) r j

theorem slice (_ok : Exact P t) (u : Inside.Data k)
    (i : Fin (Inside.cuts k)) (r : ℕ) (le : r<cost P t i u) :
    ∃! j, barrier P t u i r j :=
  horizontal P _ _ _ (t u) r le

theorem distinct {u : Inside.Data k} {i k' : Fin (Inside.cuts k)} {r s j : ℕ}
    (x : barrier P t u i r j) (y : barrier P t u k' s j) : i=k' ∧ r=s := by
  have eq := once k (Tape.unique x.2.2.1 y.2.2.1)
  subst k'
  exact ⟨rfl,x.2.1.symm.trans y.2.1⟩

theorem certificate (g : Circuit.Compile G) (c : Circuit.cycle σ) (ok : Exact P t)
    {u : Inside.Data k} {i : Fin (Inside.cuts k)} {r j : ℕ} (a : barrier P t u i r j) :
    let start := P.start (input u u)
    Tape.passes P (orbit P.next j start) (wall k i) ∧
    ∃ v : Inside.Data k, u≠v ∧
      (Tape.trail P (wall k i) j start <+: history P t i v) ∧
      ¬(Tape.trail P (wall k i) (j+1) start <+: history P t i v) ∧
      input u u ∈ Circuit.fullTour G σ ∧ input u v ∈ Circuit.obstruction G σ ∧
      ∀ b : W, b.length=2 →
        Static.valid (input u v) b ∧
        Static.value (Static.base (input u u)) b=1 ∧
        Static.value (Static.base (input u v)) b=0 ∧
        Circuit.splitAt G σ (input u v) b ∧
        (∀ n, 0<n → ¬Circuit.sharedRing (input u v) b n) := by
  intro start
  have same : history P t i u=Tape.trail P (wall k i) (t u) start := rfl
  obtain ⟨pass,v,ne,yes,no⟩ := distinguishes P _ _ _ same (sep ok i) a.2 a.1
  have mismatch : input u v∉Circuit.closed := mt (language u v).mp ne.symm
  refine ⟨pass,v,ne.symm,yes,no,?_,?_,?_⟩
  · rw [Circuit.tour_eq g c,language]
  · rw [Circuit.opposite_problem g c];exact mismatch
  · intro b h
    have s := (valid_iff u v _).mpr h
    have bad : ¬Circuit.completeAt (input u v) b := fun p => mismatch ⟨_,p⟩
    exact ⟨s,(value u u _ h).trans (ite_eq_left rfl),(value u v _ h).trans (ite_eq_right ne.symm),
      (Circuit.local_split g c s).mpr bad,fun n hn => mt (Circuit.one_ring s n hn).mp bad⟩

theorem positive (ok : Exact P t) (pos : 0<k) (u : Inside.Data k) (i : Fin (Inside.cuts k)) :
    1 ≤ cost P t i u := by
  let _ : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  exact Horizontal.must_branch _ (sep ok i) u

theorem sparse (ok : Exact P t) (r : ℕ) :
    ∃ bad : Finset (Inside.Data k), bad.card≤Inside.cuts k*P.states^r ∧
      ∀ u∉bad, (∀ i, r<cost P t i u) ∧ Inside.cuts k*(r+1)≤t u ∧
        ∀ i q, q≤r → ∃! j, barrier P t u i q j := by
  let short (i) := univ.filter fun u => cost P t i u≤r
  have single (i) : (short i).card ≤ P.states^r := by
    let U := short i
    let f : ↥U → List (Fin P.states) := fun u => Horizontal.reduced (history P t i) u.val
    have clean : Inside.Coding.independent f :=
      fun x y h => Subtype.ext (Horizontal.irreducible _ (sep ok i) _ _ h)
    have bound (u : ↥U) : (f u).length≤r := (mem_filter.mp u.property).2
    have kraft := Inside.Coding.clean_kraft f clean r bound
    have q := sum_le_sum (s:=univ) (f:=fun _ : ↥U => (1:ℕ))
      (g:=fun u => P.states^(r-(f u).length)) (fun _ _ => Nat.pow_pos (Fin.pos P.entry))
    simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_coe] using q.trans kraft
  refine ⟨univ.biUnion short,?_,fun u miss => ?_⟩
  · apply card_biUnion_le.trans
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => single i)
  · have big (i) : r<cost P t i u := lt_of_not_ge fun small =>
      miss (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,small⟩⟩)
    have sum := sum_le_sum (s:=univ) (f:=fun _ => r+1) (g:=fun i => cost P t i u)
      (fun i _ => big i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
    exact ⟨big,sum.trans (pay _ _ _),fun i q le => slice ok u i q (lt_of_le_of_lt le (big i))⟩

theorem all_runs {M : TM l} {T S : ℕ → ℕ}
    (run : M.DecidesInTimeSpace Circuit.closed T S) (k : ℕ) (pos : 0<k) :
    let P := Multiple.single M (S (N k))
    let b := Multiple.exponent M (S (N k))
    ∃ t : Inside.Data k → ℕ, Exact P t ∧
      (∀ u j, Horizontal.stopped M (input u u) j ↔ j=t u) ∧
      (∀ u i, ∃! j, barrier P t u i 0 j) ∧
      (Inside.populationSize k*(64*k^7) ≤ b*∑ u,bill P t u) ∧
      ∀ r, ∃ bad : Finset (Inside.Data k), bad.card≤Inside.cuts k*2^(b*r) ∧
        ∀ u∉bad, Inside.cuts k*(r+1)≤t u ∧
          ∀ i q, q≤r → ∃! j, barrier P t u i q j := by
  intro P b
  obtain ⟨t,ok,stops,_⟩ := actual run k
  have cap : P.states≤2^b := (Nat.le_succ _).trans (Multiple.width M _)
  refine ⟨t,ok,stops,fun u i => slice ok u i 0 (positive ok pos u i),
    mean ok cap,fun r => ?_⟩
  obtain ⟨bad,h,e⟩ := sparse ok r
  exact ⟨bad,h.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left cap _).trans_eq
    (pow_mul _ _ _).symm)),fun u hu => (e u hu).2⟩

end
end Elevator.Wall
#print axioms Elevator.Wall.distinct
#print axioms Elevator.Wall.certificate
#print axioms Elevator.Wall.all_runs
