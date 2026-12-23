import SlotDistance
import SlotUniform

/-! Sharp threshold for approximation to any family of retractions.
The target retractions need not be computed. Only the approximants
are observed. The sufficient construction has a three-valued finite
instruction set (identity, reflection to the upper half, real part).
The lower bound requires only one uniformly computable strict test.
No oracle or unit-cost real computation is assumed. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Register (Gate)
open Thread (Public Built best)
open Plain (sound)
open Reverse (firstSet selected)
def distanceTest (A : Reader) : Gate :=
  fun x a => decide (dist (A x a focus) focus<1/2)
def elementary (f g : Gate) : Reader :=
  fun x a p => if f x a then map (g x a) p else axis p
def approximates (D : Gate) (R A : Reader) (r : ℝ) :=
  ∀ x a, a∈firstSet D x → ∀ p∈oval, dist (A x a p) (R x a p)≤r

def easy (C : W → W) (D : Gate) (r : ℝ) :=
  ∃ f g R, Public f ∧ Public g ∧ realizer C D R ∧ approximates D R (elementary f g) r
def weak (C : W → W) (D : Gate) (r : ℝ) :=
  ∃ R A, realizer C D R ∧ Public (distanceTest A) ∧
    ∀ x a, a∈firstSet D x → dist (A x a focus) (R x a focus)≤r
variable {C G : W → W} {D f g : Gate} {r : ℝ}

theorem identity_or_fold (b : Bool) :
    dist (map b focus) focus < 1/2 ↔ b=true := by
  cases b
  · have v := lower_bound (retract.2.1 test_point.1)
    change dist (fold focus) focus < 1/2 ↔ false=true
    exact iff_of_false (by linarith) Bool.false_ne_true
  change dist focus focus < 1/2 ↔ true=true
  norm_num

theorem marked (p : Public f) (q : Public g) : Public (distanceTest (elementary f g)) := by
  refine (p.and q).of_iff fun z => ?_
  rw [distanceTest,decide_eq_true_eq,elementary]
  split
  · rename_i h;rw [identity_or_fold];exact and_iff_right h
  rename_i h
  rw [axis_focus];exact iff_of_false (fun a => h a.1) (lt_irrefl _)

theorem weaker (a : easy C D r) : weak C D r := by
  obtain ⟨f,g,R,p,q,h,v⟩ := a
  exact ⟨R,_,h,marked p q,fun x t u => v x t u focus test_point.1⟩

def distinguish : Gate := fun x a => decide (¬best x a)
def standard : Reader := fun x a => map (distinguish x a)
theorem correct (c : ∀ x, Positive.compiled x (C x)) (D : Gate) :
    realizer C D standard :=
  fun x a v => (choice (c x) _ a v _).mpr decide_eq_true_iff

theorem trivial (c : ∀ x, Positive.compiled x (C x)) (D : Gate) (h : (1:ℝ)/2≤r) :
    easy C D r :=
  ⟨fun _ _ => false,fun _ _ => false,standard,FPPred.const _,FPPred.const _,
    correct c D,fun _ _ _ _ l => (common_approx l _).trans h⟩

theorem enough (c : ∀ x, Positive.compiled x (C x)) (D : Gate)
    (e : P=NP) (n : 0≤r) : easy C D r := by
  have u : coNP=P := (NP_eq_coNP_of_P_eq_NP e).symm.trans e.symm
  have p : Boundary.peak∈P := u ▸ Boundary.co_complete.1
  have k : FPPred (fun z => z∈Boundary.peak) := exists_decisionFn_of_mem_P p
  have f : Public distinguish := k.not.of_iff (fun _ => decide_eq_true_iff.symm)
  exact ⟨fun _ _ => true,distinguish,standard,FPPred.const _,f,correct c D,
    fun x a _ z _ => (dist_self (standard x a z)).trans_le n⟩

theorem necessary (c : ∀ x, Positive.compiled x (C x))
    (b : ∀ x, Built x (G x)) (s : ∀ x, sound x (G x) (D x)) (u : Public D)
    (p : weak C D r) (t : r<1/2) : P=NP := by
  obtain ⟨R,A,h,f,g⟩ := p
  let L : Language := {z | selected D (pairFst z) (pairSnd z) ∧
      ¬ distanceTest A (pairFst z) (pairSnd z)=true}
  have l : L∈P := FPPred.mem_P ((Reverse.public_selection u).and f.not)
  refine Boundary.deterministic.mp ⟨L,l,fun x => (Boundary.unique_repair _ _).mpr ?_⟩
  intro a
  simp only [L,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,distanceTest,decide_eq_true_eq]
  constructor
  · rintro ⟨v,n⟩
    have q := Reverse.first_mem.mpr v
    exact not_not.mp (mt (barrier c h q (g _ _ q) t).mpr n)
  intro y
  have q := selected_top b s y
  exact ⟨Reverse.first_mem.mp q,mt (barrier c h q (g _ _ q) t).mp (not_not.mpr y)⟩

theorem exact_threshold (c : ∀ x, Positive.compiled x (C x))
    (b : ∀ x, Built x (G x)) (s : ∀ x, sound x (G x) (D x)) (u : Public D)
    (n : 0≤r) :
    (easy C D r ↔ P=NP ∨ 1/2≤r) ∧ (weak C D r ↔ P=NP ∨ 1/2≤r) := by
  have a : weak C D r → P=NP ∨ 1/2≤r :=
    fun h => or_iff_not_imp_right.mpr fun g => necessary c b s u h (lt_of_not_ge g)
  have v : P=NP ∨ 1/2≤r → easy C D r :=
    fun z => z.elim (fun h => enough c D h n) (trivial c D)
  exact ⟨⟨a ∘ weaker,v⟩,⟨a,weaker ∘ v⟩⟩

end
end KnotRoundTrip.Next.SlotSpace
